import ShrincsGolfCandidate.V3.Compact2942.VerifyTailState
import ShrincsGolfCandidate.V3.Compact2942.VerifyTailFields

namespace ShrincsGolfCandidate.V3.Compact2942.VerifyTail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon VerifyBlocks
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

private theorem counter_word (g : BitVec 22) (j : Nat) (hj : j<8) :
    BitVec.ofNat 64 (8*g.toNat) + BitVec.ofNat 64 j = (g ++ BitVec.ofNat 3 j).setWidth 64 := by
  rw [←BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,BitVec.toNat_setWidth,BitVec.toNat_append,
      ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.ofNat 3 j).isLt,Nat.shiftLeft_eq,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : j<2^3)]
  congr 1;omega

private theorem store_words {m pk short j s} (st : StoreInputs m pk short j s) :
    (store.res.toState s).getMem 3040=old0 (tailWord short 0) (s.getReg .x20) ∧
    (store.res.toState s).getMem 3048=old1 (tailWord short 0) (tailWord short 1) (s.getReg .x21) ∧
    (store.res.toState s).getMem 3056=old2 (s.getReg .x21) (s.getReg .x22) (s.getReg .x23) (s.getReg .x24 + s.getReg .x25) ∧
    (store.res.toState s).getMem 3064=old3 (tailWord short 1) (tailWord short 2) (s.getReg .x24 + s.getReg .x25) := by
  rw [←st.x8,←st.x9,←st.x18]
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem restored_words {m pk short j raw s}
    (rest : Wire.restore short (BitVec.ofNat 3 j) = some raw) (hj : j<8) (st : StoreInputs m pk short j s) :
    (store.res.toState s).getMem 3040 = raw.extractLsb' (23296+64*0) 64 ∧
    (store.res.toState s).getMem 3048 = raw.extractLsb' (23296+64*1) 64 ∧
    (store.res.toState s).getMem 3056 = raw.extractLsb' (23296+64*2) 64 ∧
    (store.res.toState s).getMem 3064 = raw.extractLsb' (23296+64*3) 64 := by
  obtain ⟨q,rfl⟩:=Wire.compactView.symm.surjective short
  simp only [Wire.restore, Wire.restoreWith, Equiv.apply_symm_apply] at rest
  split at rest
  next hu =>
    injection rest with ep
    subst raw
    obtain ⟨h0,h1,h2,h3⟩:=hu.2
    obtain ⟨s0,s1,s2,s3⟩:=store_words st
    rw [s0,s1,s2,s3,st.x20,st.x21,st.x22,st.x23,st.x24,st.x25,Equiv.apply_symm_apply,
        counter_word _ _ hj]
    simp only [Wire.rebuildWith, Counters.decodeWith, Nat.add_zero, long_parts, tail_parts]
    rw [←BitVec.setWidth_ofNat_of_le_of_lt (by decide : 23≤64) h0,
        ←BitVec.setWidth_ofNat_of_le_of_lt (by decide : 23≤64) h1,
        ←BitVec.setWidth_ofNat_of_le_of_lt (by decide : 23≤64) h2,
        ←BitVec.setWidth_ofNat_of_le_of_lt (by decide : 22≤64) h3]
    exact ⟨output0 ..,output1 ..,output2 ..,output3 ..⟩
  next => contradiction

private theorem long_zero (m : Message) (pk : PublicKey) (r : Wire.Long) (a : Word) (ha : 8192≤a.toNat) :
    (initialState Images.submission .verify (m,pk,r)).getMem a=0 := by
  have eq := congrArg (fun s : MachineState=>s.getMem a) (long_eq m pk r)
  exact eq.trans (loader_zero _ _ _ _ (by decide) ha)

private theorem long_word (m : Message) (pk : PublicKey) (r : Wire.Long) (off : Nat)
    (ha : off%8=0) (hb : off<2944) :
    (initialState Images.submission .verify (m,pk,r)).getMem (BitVec.ofNat 64 (128+off)) =
      r.extractLsb' (8*off) 64 := by
  have eq := congrArg (fun s : MachineState=>s.getMem (BitVec.ofNat 64 (128+off))) (long_eq m pk r)
  refine eq.trans ?_
  rw [loader,MachineState.getMem_setReg]
  exact written_value _ _ _ _ _ (by decide) ha hb

private theorem same_resume {t src : MachineState} (hr : t.regs=(VerifyFirst.afterLui src).regs)
    (hp : t.pc=0x1004) (hm : ∀ a, t.getMem a=src.getMem a) (hx : Aux src t) : t=VerifyFirst.afterLui src :=
  Rv.MachineState.ext' hr (funext hm) hx.code hp hx.committed hx.publicValues hx.privateInput hx.inputBufBase

theorem store_restores_with {m pk short j raw s} (rest : Wire.restore short (BitVec.ofNat 3 j)=some raw)
    (hj : j<8) (st : StoreInputs m pk short j s)
    (regs : (store.res.toState s).regs = (VerifyFirst.afterLui (initialState Images.submission .verify (m,pk,raw))).regs) :
    store.res.toState s = VerifyFirst.afterLui (initialState Images.submission .verify (m,pk,raw)) := by
  have hx := ((source_aux m pk short raw).trans st.aux).trans (Aux.result store.res s)
  apply same_resume regs rfl _ hx
  intro a
  by_cases sc : scratch a
  · exact (scratch_zero s a sc).trans (long_zero m pk raw a (scratch_ge a sc)).symm
  by_cases ht : isTail a
  · obtain ⟨r0,r1,r2,r3⟩:=restored_words rest hj st
    simp only [isTail,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with h|h|h|h <;> subst a
    · exact r0.trans (long_word m pk raw 2912 (by decide) (by decide)).symm
    · exact r1.trans (long_word m pk raw 2920 (by decide) (by decide)).symm
    · exact r2.trans (long_word m pk raw 2928 (by decide) (by decide)).symm
    · exact r3.trans (long_word m pk raw 2936 (by decide) (by decide)).symm
  · exact (store_off s a ht sc).trans ((st.mem a sc).trans (loader_off_tail m pk rest a ht))

end ShrincsGolfCandidate.V3.Compact2942.VerifyTail
