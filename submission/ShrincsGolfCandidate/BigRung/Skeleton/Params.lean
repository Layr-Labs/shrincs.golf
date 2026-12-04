/-
PLANNING SKELETON (ARCH stream) for the big-rung certificate, frozen design A39-3312.
Never submitted. `sorry` is allowed in this directory and only here; this file has none.

Parameters of the frozen set (`big/SPEC.md` section 2) and every numeral of `big/SPEC.md` 9-11.

INTEGRATION (l1/b-int): the skeleton's own copy was promoted verbatim to SPEC-A's `Spec/Params.lean` (same
names, same statements). This file now only re-exports SPEC-A's constants under the skeleton's namespace, so
`Skeleton.X` and `Spec.X` are the SAME constant (an alias, not a copy): there is one definition of every
parameter in the tree.
-/
import ShrincsGolfCandidate.BigRung.Spec.Params

namespace ShrincsGolfCandidate.BigRung.Skeleton

export ShrincsGolfCandidate.BigRung.Spec (Layer lowerLayer topLayer LAYERS layer HYPERTREE_BITS offset keyBits offset_eq height_sum keyBits_values opkBlocks opkBlocks_values radix_products_fit layer_security_side FOREST_TREES FOREST_HEIGHT CHILDREN child CODEWORDS RANK_BITS REVEALED CHILD_VALUES codewords_eq codewords_fit child_values_eq child_security_side GATE_BITS GATE_THRESHOLD DIGEST_COUNTER_BITS childIndexOffset rankOffset digest_width digest_offsets SLOTS TAIL_BITS SIGNATURE_BYTES slots_eq tail_bits_eq signature_bytes_eq forestOffset layerOffset TAIL_OFFSET layout_consistent DIGEST_CUTOFF LAYER_CUTOFF layer_cutoff_eq LOWER_CODEWORDS TOP_CODEWORDS layerCodewords layer_codewords_range ADMISSIBLE_NUM ADMISSIBLE_DEN admissible_range keyCalls keyBlocks treeCalls treeBlocks fpkBlocks fgrpBlocks frootBlocks few_time_blocks childCalls childBlocks forestCalls forestBlocks KEYGEN_CALLS KEYGEN_BLOCKS SIGN_FIXED_CALLS SIGN_FIXED_BLOCKS VERIFY_CALLS VERIFY_BLOCKS keygen_counts sign_fixed_counts sign_components verifyTreeCalls verifyLayerCalls verify_counts verify_rejection_points CYCLE_CLAIM cycle_claim_eq verify_blocks_fit keygen_blocks_fit sign_worst_case )

end ShrincsGolfCandidate.BigRung.Skeleton
