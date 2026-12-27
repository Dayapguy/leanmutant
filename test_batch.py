import json
from pathlib import Path
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor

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
