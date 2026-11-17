import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_submission import check, VERIFICATION_CYCLES_PER_BYTE


class PolicyTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.root = Path(self.temp.name)
        (self.root / 'SigGolfCandidate').mkdir()
        (self.root / 'Solution.lean').write_text('import SigGolfCandidate.Helper\n')
        (self.root / 'SigGolfCandidate' / 'Helper.lean').write_text('import SigGolf\n')
        self.claim = {'S': 8, 'C': 8, 'A': 12,
                      'layout': {'message': 0, 'secret_key': 32, 'public_key': 64,
                                 'signature': 96}}
        self.write_claim()

    def write_claim(self):
        (self.root / 'claim.json').write_text(json.dumps(self.claim))

    def tearDown(self):
        self.temp.cleanup()

    def test_valid_layout_and_score(self):
        value = check(self.root)
        self.assertTrue(value['ok'], value['errors'])
        self.assertNotIn('score', value)

    def test_policy_does_not_emit_an_unverified_score(self):
        self.claim['C'] = 1
        self.write_claim()
        value = check(self.root)
        self.assertTrue(value['ok'], value['errors'])
        self.assertNotIn('score', value)
        self.claim['S'] = 4
        self.write_claim()
        value = check(self.root)
        self.assertTrue(value['ok'], value['errors'])
        self.assertNotIn('score', value)

    def test_cycle_density_boundary(self):
        self.claim['C'] = 16000
        self.write_claim()
        self.assertTrue(check(self.root)['ok'])
        self.claim['C'] = 16001
        self.write_claim()
        value = check(self.root)
        self.assertFalse(value['ok'])
        self.assertIn('verification cycles C exceed 2000 per signature byte', value['errors'][0])

    def test_density_uses_signature_bytes(self):
        self.claim['S'] = 1
        self.claim['C'] = 2000
        self.write_claim()
        self.assertTrue(check(self.root)['ok'])
        self.claim['C'] = 2001
        self.write_claim()
        self.assertFalse(check(self.root)['ok'])

    def test_zero_signature_requires_zero_cycles(self):
        self.claim['S'] = 0
        self.claim['C'] = 0
        self.write_claim()
        self.assertTrue(check(self.root)['ok'])
        self.claim['C'] = 1
        self.write_claim()
        self.assertFalse(check(self.root)['ok'])

    def test_cycle_limit_matches_trusted_lean_parameter(self):
        parameters = (Path(__file__).resolve().parents[2] / 'SigGolf/Parameters.lean').read_text()
        self.assertRegex(parameters,
                         rf'\bdef VERIFICATION_CYCLES_PER_BYTE : Nat := {VERIFICATION_CYCLES_PER_BYTE}\b')

    def test_maximum_signature_cycle_boundary(self):
        self.claim['S'] = 1 << 14
        self.claim['C'] = 32768000
        self.write_claim()
        self.assertTrue(check(self.root)['ok'])
        self.claim['C'] += 1
        self.write_claim()
        self.assertFalse(check(self.root)['ok'])

    def test_cross_import_is_rejected(self):
        (self.root / 'SigGolfCandidate' / 'Helper.lean').write_text('import SigGolfCandidateX.Helper\n')
        value = check(self.root)
        self.assertFalse(value['ok'])
        self.assertIn('outside the allowed modules', value['errors'][0])

    def test_symlink_and_archive_file_are_rejected(self):
        (self.root / 'SigGolfCandidate' / 'Alias.lean').symlink_to('Helper.lean')
        (self.root / 'notes.zip').write_bytes(b'irrelevant')
        value = check(self.root)
        self.assertFalse(value['ok'])
        self.assertGreaterEqual(len(value['errors']), 2)

    def test_signature_must_fit_memory_layout(self):
        self.claim['S'] = 16
        self.claim['layout']['signature'] = (1 << 24) - 8
        self.write_claim()
        value = check(self.root)
        self.assertFalse(value['ok'])
        self.assertIn('signature buffer exceeds 16 MiB memory', value['errors'][0])

    def test_signature_size_is_capped(self):
        self.claim['S'] = 1 << 14
        self.write_claim()
        value = check(self.root)
        self.assertTrue(value['ok'], value['errors'])
        self.claim['S'] += 1
        self.write_claim()
        value = check(self.root)
        self.assertFalse(value['ok'])
        self.assertIn('outside the competition bounds', value['errors'][0])

    def test_legacy_sizes_are_rejected(self):
        for key in ('W', 'K'):
            with self.subTest(key=key):
                self.claim[key] = 0
                self.write_claim()
                value = check(self.root)
                self.assertFalse(value['ok'])
                self.assertIn('exactly S, C, A, and layout', value['errors'][0])
                del self.claim[key]

    def test_legacy_offsets_are_rejected(self):
        for key in ('cache', 'witness'):
            with self.subTest(key=key):
                self.claim['layout'][key] = 128
                self.write_claim()
                value = check(self.root)
                self.assertFalse(value['ok'])
                self.assertIn('exactly the four buffer offsets', value['errors'][0])
                del self.claim['layout'][key]

    def test_overlapping_buffers_are_rejected(self):
        self.claim['layout']['signature'] = 64
        self.write_claim()
        value = check(self.root)
        self.assertFalse(value['ok'])
        self.assertIn('public_key and signature buffers overlap', value['errors'][0])

    def test_unaligned_offset_is_rejected(self):
        self.claim['layout']['message'] = 1
        self.write_claim()
        value = check(self.root)
        self.assertFalse(value['ok'])
        self.assertIn('message offset is not 8-byte aligned', value['errors'][0])

    def test_empty_signature_may_share_an_address(self):
        self.claim['S'] = 0
        self.claim['C'] = 0
        self.claim['layout']['signature'] = self.claim['layout']['public_key']
        self.write_claim()
        value = check(self.root)
        self.assertTrue(value['ok'], value['errors'])

    def test_custom_layout_is_accepted(self):
        self.claim['layout'] = {'message': 0x40000, 'secret_key': 0x40100,
                                'public_key': 0x40200,
                                'signature': 0x100000}
        self.write_claim()
        value = check(self.root)
        self.assertTrue(value['ok'], value['errors'])


if __name__ == '__main__':
    unittest.main()
