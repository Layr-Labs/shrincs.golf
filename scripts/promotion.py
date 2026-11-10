"""Promotion ranking, independent of the correctness/admissibility contract."""

# An even width below the 53-bit exact-integer limit of JSON number consumers.
SCORE_BITS = 52
COMPONENT_BITS = SCORE_BITS // 2
COMPONENT_LIMIT = 1 << COMPONENT_BITS


def promotion_score(signature_bytes: int, algorithm_bytes: int) -> int:
    """Rank signature bytes first, breaking ties by algorithm bytes; lower wins."""
    for value in (signature_bytes, algorithm_bytes):
        if type(value) is not int or not 0 <= value < COMPONENT_LIMIT:
            raise ValueError(f"promotion sizes must be integers in [0, {COMPONENT_LIMIT})")
    return (signature_bytes << COMPONENT_BITS) | algorithm_bytes
