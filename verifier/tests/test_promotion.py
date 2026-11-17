"""Ranking boundaries and fail-closed publication of verified scores."""
import contextlib
import io
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "verifier"))
from promotion import promotion_score, MAX_ALGORITHM_BYTES, MAX_SIGNATURE_BYTES
from check_submission import claim


class PromotionTests(unittest.TestCase):
    def test_signature_priority_even_at_program_size_extremes(self):
        for size in (0, 1, 5777, MAX_SIGNATURE_BYTES - 1):
            self.assertLess(promotion_score(size, MAX_ALGORITHM_BYTES),
                            promotion_score(size + 1, 0))

    def test_smaller_program_breaks_equal_signature_tie(self):
        self.assertLess(promotion_score(5777, 100), promotion_score(5777, 101))
        self.assertEqual(promotion_score(5777, 100), promotion_score(5777, 100))

    def test_packed_score_round_trip_and_json_precision(self):
        score = promotion_score(MAX_SIGNATURE_BYTES, MAX_ALGORITHM_BYTES)
        self.assertEqual(score >> 26, MAX_SIGNATURE_BYTES)
        self.assertEqual(score & ((1 << 26) - 1), MAX_ALGORITHM_BYTES)
        self.assertLess(score, 1 << 53)
        self.assertEqual(int(float(score)), score)
        self.assertEqual(json.loads(json.dumps(score)), score)

    def test_invalid_components(self):
        for value in (-1, True, 1.5, "12", None):
            for args in ((value, 12), (8, value)):
                with self.subTest(args=args), self.assertRaises(ValueError):
                    promotion_score(*args)
        for args in ((MAX_SIGNATURE_BYTES + 1, 0), (0, MAX_ALGORITHM_BYTES + 1),
                     (0, 1 << 26)):
            with self.subTest(args=args), self.assertRaises(ValueError):
                promotion_score(*args)

    def test_policy_requires_bounded_algorithm_claim(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "claim.json"
            value = {"S": 8, "C": 16000, "A": MAX_ALGORITHM_BYTES,
                     "layout": {"message": 0, "secret_key": 32,
                                "public_key": 64, "signature": 96}}
            path.write_text(json.dumps(value))
            self.assertEqual(claim(path)["A"], MAX_ALGORITHM_BYTES)
            for invalid in (-1, True, 1.5, "12", MAX_ALGORITHM_BYTES + 1):
                value["A"] = invalid
                path.write_text(json.dumps(value))
                with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                    claim(path)
            del value["A"]
            path.write_text(json.dumps(value))
            with self.assertRaises(ValueError):
                claim(path)

    def test_no_score_published_for_failed_or_inconsistent_verification(self):
        baseline = {"status": "verified", "claim": {"S": 8, "C": 16000, "A": 12},
                    "algorithm_bytes": 12, "score": promotion_score(8, 12),
                    "contract_commit": "test-contract"}
        for updates, exit_code in (({}, 1), ({"status": "rejected"}, 0),
                                   ({"algorithm_bytes": 13}, 0), ({"score": 8}, 0),
                                   ({"contract_commit": "other-contract"}, 0)):
            with self.subTest(updates=updates, exit_code=exit_code):
                with tempfile.TemporaryDirectory() as directory:
                    previous = Path.cwd()
                    try:
                        os.chdir(directory)
                        Path("scripts").mkdir()
                        score_path = Path("scripts/score.json")
                        score_path.write_text('{"score": 1}')
                        report = baseline | updates
                        with patch("sys.platform", "linux"), \
                             patch("subprocess.run", return_value=subprocess.CompletedProcess(
                                 [], exit_code, stdout=json.dumps(report))), \
                             patch("subprocess.check_output", return_value="test-contract\n"), \
                             contextlib.redirect_stdout(io.StringIO()), \
                             self.assertRaises(SystemExit):
                            runpy.run_path(str(ROOT / "scripts/run.py"), run_name="__main__")
                        self.assertFalse(score_path.exists())
                    finally:
                        os.chdir(previous)
