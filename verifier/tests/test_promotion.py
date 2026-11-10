import contextlib
import io
import json
from pathlib import Path
import runpy
import sys
import tempfile
import unittest
from unittest.mock import patch

SCRIPTS = Path(__file__).resolve().parents[2] / 'scripts'
sys.path.insert(0, str(SCRIPTS))
from promotion import COMPONENT_LIMIT, promotion_score


class PromotionTests(unittest.TestCase):
    def test_signature_size_dominates_every_algorithm_size(self):
        self.assertLess(promotion_score(7, COMPONENT_LIMIT - 1), promotion_score(8, 0))

    def test_algorithm_size_breaks_signature_ties(self):
        self.assertLess(promotion_score(8, 63), promotion_score(8, 64))
        self.assertEqual(promotion_score(8, 64), (8 << 26) | 64)

    def test_zero_and_maximum_round_trip_exactly(self):
        self.assertEqual(promotion_score(0, 0), 0)
        value = promotion_score(COMPONENT_LIMIT - 1, COMPONENT_LIMIT - 1)
        self.assertEqual(value, (1 << 52) - 1)
        self.assertEqual(int(float(value)), value)
        self.assertEqual(value >> 26, COMPONENT_LIMIT - 1)
        self.assertEqual(value & (COMPONENT_LIMIT - 1), COMPONENT_LIMIT - 1)

    def test_rejects_overflow_and_non_integer_fields(self):
        for bad in (-1, COMPONENT_LIMIT, True, 1.5, '8', None):
            for pair in ((bad, 0), (0, bad)):
                with self.subTest(pair=pair), self.assertRaises(ValueError):
                    promotion_score(*pair)


class RunnerTests(unittest.TestCase):
    def run_report(self, report, returncode=0):
        # Keep the real wrapper's file writes isolated, without changing process cwd.
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / 'score.json'
            output.write_text('{"score": 123}')
            result = type('Result', (), {'stdout': json.dumps(report), 'returncode': returncode})()
            with patch('pathlib.Path', return_value=output), \
                 patch('sys.platform', 'linux'), \
                 patch('subprocess.run', return_value=result), \
                 patch('subprocess.check_output', return_value='abc\n'), \
                 contextlib.redirect_stdout(io.StringIO()):
                try:
                    runpy.run_path(str(SCRIPTS / 'run.py'), run_name='__main__')
                except SystemExit as exc:
                    self.assertFalse(output.exists(), 'failed run retained a score')
                    return exc.code, None
            return 0, json.loads(output.read_text())

    def report(self):
        return {'status': 'verified', 'contract_commit': 'abc', 'algorithm_bytes': 64,
                'claim': {'S': 8, 'C': 16, 'W': 32, 'A': 64}}

    def test_verified_submission_gets_promotion_score(self):
        code, output = self.run_report(self.report())
        self.assertEqual(code, 0)
        self.assertEqual(output['score'], (8 << 26) | 64)
        self.assertEqual(output['metrics']['algorithmBytes'], 64)

    def test_compressions_do_not_affect_ranking(self):
        report = self.report()
        _, first = self.run_report(report)
        report['claim']['C'] = 0
        _, second = self.run_report(report)
        self.assertEqual(first['score'], second['score'])

    def test_failure_removes_stale_score(self):
        report = self.report()
        report['status'] = 'rejected'
        self.assertNotEqual(self.run_report(report)[0], 0)
        self.assertNotEqual(self.run_report(self.report(), returncode=1)[0], 0)

    def test_inconsistent_metrics_and_contract_are_rejected(self):
        for field, value in [('algorithm_bytes', 65), ('algorithm_bytes', True),
                             ('contract_commit', 'other')]:
            report = self.report()
            report[field] = value
            self.assertNotEqual(self.run_report(report)[0], 0)

    def test_overflow_is_rejected(self):
        report = self.report()
        report['algorithm_bytes'] = report['claim']['A'] = COMPONENT_LIMIT
        self.assertNotEqual(self.run_report(report)[0], 0)


if __name__ == '__main__':
    unittest.main()
