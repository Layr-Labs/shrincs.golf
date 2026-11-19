"""Rank accepted submissions by signature bytes, then three-program image bytes."""

MAX_SIGNATURE_BYTES = 1 << 14
MAX_ALGORITHM_BYTES = 3 * ((1 << 20) - 1)
# The three images need only 22 bits (MAX_ALGORITHM_BYTES.bit_length()).
# Retain the established 26-bit field so the score encoding stays unchanged.
SCORE_SHIFT = 26


def promotion_score(signature_bytes: int, algorithm_bytes: int) -> int:
    """Pack both sizes without overlap; lower scores are better."""
    if type(signature_bytes) is not int or not 0 <= signature_bytes <= MAX_SIGNATURE_BYTES:
        raise ValueError("signature bytes are outside the competition bounds")
    if type(algorithm_bytes) is not int or not 0 <= algorithm_bytes <= MAX_ALGORITHM_BYTES:
        raise ValueError("algorithm bytes are outside the three-program bounds")
    return (signature_bytes << SCORE_SHIFT) | algorithm_bytes
