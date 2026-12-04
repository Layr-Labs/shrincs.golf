import ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyTreeTypes
import ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyNodes
import ShrincsGolfCandidate.Bgs4.Machine.WidthHtTreeEntry
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthHt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Wire Codebook Scheme Rv Images Base TablesAndCtrs SigMem CodebookHelpers VerTree WidthVerifyInterface
set_option maxRecDepth 6000
set_option maxHeartbeats 600000
theorem subtree (tree : WidthVerifyTree.Subtree) : SubRun := by
  intro sig pk fs j p v s hp valid atTree hi digs
  let l := j.val
  let nodes := (WidthPublic.parsed fs sig).nodes
  have hb := htSigBase_bound l j.isLt
  have hs := htVf_sum valid
  have lfBound : lf l p<2^htHeight l := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hfacts : 1≤htHeight l ∧ htHeight l<32 ∧ 2^htHeight l≤4096 ∧ htL l≤23 :=
    (by decide : ∀ i : L, 1≤htHeight i.val ∧ htHeight i.val<32 ∧ 2^htHeight i.val≤4096 ∧ htL i.val≤23) j
  have ht := tree l (tr l p) (htHeight l) (lf l p) (htSigBase l) (htVf v)
    (sliceNodes nodes (htSigBase l) (htL l)) (sliceNodes nodes (htSigBase l+htL l) (htHeight l))
    (lt_of_lt_of_le j.isLt (by decide)) hfacts.1 hfacts.2.1 (lt_of_lt_of_le lfBound hfacts.2.2.1)
    (sliceNodes_len ..) (sliceNodes_len ..) hb (htVf_le valid) j.isLt (pos_next l p j.isLt hp).1 lfBound rfl
    s atTree.pc atTree.layer atTree.tree atTree.height atTree.leaf atTree.idx atTree.len atTree.w
    (by rw [atTree.sp];exact sp_init_al) (by rw [atTree.sp,sp_init_toNat];decide) (by rw [atTree.sp];exact sp_init_hi)
    (fun ci hci=>by
      have hj : ci<23 := lt_of_lt_of_le hci hfacts.2.2.2
      have dh := congrArg BitVec.toNat (digs ⟨ci,hci⟩)
      simpa [WidthDigitScan.ptr,Images.ADDR_DIGITS,wotsNat,htVf,hj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show (v ⟨ci,hj⟩).val<256 by have := (v ⟨ci,hj⟩).isLt;omega)] using dh)
    (fun i hi' => by
      rw [sliceNodes_getElem nodes (htSigBase l) (htL l) (by omega) i hi']
      exact WidthVerifyNodes.all_nodes hi ⟨htSigBase l+i,by rw [sliceNodes_len] at hi';omega⟩)
    (fun i hi' => by
      rw [sliceNodes_getElem nodes (htSigBase l+htL l) (htHeight l) hb i hi',sliceNodes_len]
      exact WidthVerifyNodes.all_nodes hi ⟨htSigBase l+htL l+i,by rw [sliceNodes_len] at hi';omega⟩)
  dsimp only at ht
  rw [hs] at ht
  apply ht.conseq le_rfl
  rintro t r c ⟨pc,v0,v1,v2,idx,regs,mem,_,cy,_,_⟩ _
  rw [atTree.sp] at mem
  refine ⟨⟨?_,(regs _ (by decide)).trans atTree.sp,(regs _ (by decide)).trans atTree.gp,
    (regs _ (by decide)).trans atTree.tree,idx.trans (congrArg (BitVec.ofNat 64) (htSigBase_step _ j.isLt)),v0,v1,v2⟩,
    scratch hi mem safe_tree,cy⟩
  rw [pc,atTree.ra];decide
#print axioms subtree
end ShrincsGolfCandidate.Bgs4.Machine.WidthHt
