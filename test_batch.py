import json
from pathlib import Path
import tempfile
import unittest
from concurrent.futures import Future, ThreadPoolExecutor
from unittest.mock import Mock, patch

import check


class BatchTest(unittest.TestCase):
    def test_records(self):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "set.jsonl"
            rows = [{"statement": "a", "id": "test"}, {"formal_statement": "b"}]
            path.write_text("\n\n".join(map(json.dumps, rows)), encoding="utf-8-sig")
            self.assertEqual(list(check.records(path, None)), [("test", "a"), ("set:2", "b")])
            path = path.with_suffix(".json")
            path.write_text(json.dumps(rows), encoding="utf-8-sig")
            self.assertEqual(list(check.records(path, None)), [("test", "a"), ("set:2", "b")])

    def test_bounded_work_and_failure(self):
        submitted = []

        def items():
            for n in range(100):
                submitted.append(n)
                yield n

        def run(n):
            return 10 // n

        with ThreadPoolExecutor(2) as ex:
            seen = set()
            for item, future in check.completed_checks(ex, run, items(), 2):
                self.assertLessEqual(len(submitted) - len(seen), 4)
                if item == 0:
                    with self.assertRaises(ZeroDivisionError):
                        future.result()
                else:
                    self.assertEqual(future.result(), run(item))
                self.assertNotIn(item, seen)
                seen.add(item)
            self.assertEqual(seen, set(range(100)))
            self.assertEqual(list(check.completed_checks(ex, run, [], 2)), [])

    def test_completion_order_and_early_close(self):
        futures = [Future() for _ in range(5)]
        ex = Mock()

        def submit(fn, i):
            if i == 3:
                futures[2].set_exception(RuntimeError("bad statement"))
                futures[0].set_result(0)
            return futures[i]

        ex.submit.side_effect = submit
        checks = check.completed_checks(ex, None, range(5), 2)
        i, failed = next(checks)
        self.assertEqual(i, 2)
        with self.assertRaises(RuntimeError):
            failed.result()
        self.assertEqual(next(checks)[0], 0)
        checks.close()
        self.assertTrue(all(futures[i].cancelled() for i in [1, 3, 4]))

    def test_invalid_jobs_and_submit_failure(self):
        ex = Mock()
        with self.assertRaises(ValueError):
            list(check.completed_checks(ex, None, [1], 0))
        pending = Future()
        ex.submit.side_effect = [pending, RuntimeError("pool closed")]
        with self.assertRaisesRegex(RuntimeError, "pool closed"):
            list(check.completed_checks(ex, None, range(2), 1))
        self.assertTrue(pending.cancelled())

    def test_resume_retries_only_failures_and_reports_input_order(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            out = root / "report.md"
            items = [dict(id=n, hash=n, header="", decl=n) for n in ("A", "B", "C")]
            def run(la, project, env, key, data, *args, **kwargs):
                if data["decl"] == "B":
                    raise RuntimeError("failed")
                return data
            with patch.object(check.sys, "argv", ["check", "input", "--project", temp, "--out", str(out)]), \
                 patch.object(check.sys, "stdout"), patch.object(check.sys, "stderr"), \
                 patch.object(check, "load", return_value=items), patch.object(check.lm, "load_leanaudit"), \
                 patch.object(check.lm, "compile_cores"), patch.object(check, "render", return_value="") as render, \
                 patch.object(check, "judge", return_value=("broken", [])), \
                 patch.object(check.fixes, "run_version", side_effect=run) as worker:
                self.assertEqual(check.main(), 1)
                self.assertEqual([r["id"] for r in render.call_args.args[0]], ["A", "B", "C"])
                worker.reset_mock()
                worker.side_effect = None
                self.assertEqual(check.main(), 1)
                worker.assert_called_once()
                self.assertEqual(worker.call_args.args[4]["decl"], "B")
                rows = out.with_suffix(".jsonl").read_text(encoding="utf8").splitlines()
                self.assertEqual(len(rows), 4)
                self.assertEqual(json.loads(rows[-1])["id"], "B")
