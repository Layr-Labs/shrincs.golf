import ShrincsGolfCandidate.Match.Machine.Rod

namespace ShrincsGolfCandidate.S2769.Machine.TableMove
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private theorem moveAt : CodeAt verifyImage 0x26fc#64 verifyTableMove := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1471).take 198 = verifyTableMove := by decide +kernel
  exact h ▸ List.take_prefix 198 (verifyImage.code.drop 1471)

shrincs_block move := symRun {} verifyTableMove 0x26fc#64 210

private def entryMatches : SymMem → Word → Word → Bool
  | [], _, _ => false
  | (key, val) :: rest, dst, src =>
    match key.base with
    | some _ => false
    | none => if dst = key.off then E.beq val (.ld (.c src)) else entryMatches rest dst src

private theorem entry_sound (s : MachineState) (ws : SymMem) (d a : Word)
    (h : entryMatches ws d a = true) : memEval s ws d = s.getMem a := by
  induction ws with
  | nil => simp [entryMatches] at h
  | cons pair rest ih =>
    obtain ⟨⟨base, off⟩, val⟩ := pair
    cases base with
    | some base => simp [entryMatches] at h
    | none =>
      by_cases e : d = off
      · have hv : E.beq val (.ld (.c a)) = true := by simpa [entryMatches,e] using h
        have ev := E.beq_eq hv
        simp [memEval,Addr.eval,e,ev,E.eval]
      · simp only [entryMatches,if_neg e] at h
        simpa [memEval,Addr.eval,e] using ih h

private theorem all_entries : ∀ i : Fin 96, entryMatches move.res.st.mem
    (BitVec.ofNat 64 (0xffe4f0 + 8*i.val)) (BitVec.ofNat 64 (0xfff670 + 8*i.val)) = true := by decide +kernel

private theorem move_range : move.res.st.mem.all (fun kv =>
    kv.1.base.isNone && decide (0xffe4f0 ≤ kv.1.off.toNat ∧ kv.1.off.toNat < 0xffe7f0)) = true := by decide +kernel

theorem run (s : MachineState) (p : s.pc = 0x26fc#64) (ra : s.getReg .x1 = 0x1004#64) (h : VfPackedTabsAt s) :
    ∃ t, Steps verifyImage s 198 198 t ∧ t.pc = VF_PC_unpack_sig ∧ t.getReg .x1 = 0x1004#64 ∧
      t.getReg .x2 = 0xffe4f0#64 ∧ VfTabsAt t ∧
      (∀ a : Word, a.toNat < 0xffe4f0 ∨ 0xffe7f0 ≤ a.toNat → t.getMem a = s.getMem a) := by
  let t := move.res.toState s
  have steps : Steps verifyImage s 198 198 t := symRun_sound move moveAt s p trivial
  have frame (a : Word) (ha : a.toNat < 0xffe4f0 ∨ 0xffe7f0 ≤ a.toNat) : t.getMem a = s.getMem a := by
    change memEval s move.res.st.mem a = s.getMem a
    apply memEval_frame
    intro kv hkv eq
    have ok := List.all_eq_true.mp move_range kv hkv
    obtain ⟨⟨b, off⟩, v⟩ := kv
    cases b with
    | some x => simp at ok
    | none =>
      simp only [Option.isNone_none,Bool.true_and,decide_eq_true_eq] at ok
      change a = off at eq
      subst a
      omega
  have field (i : Nat) (hi : i < 96) :
      t.getMem (BitVec.ofNat 64 (0xffe4f0+8*i)) = s.getMem (BitVec.ofNat 64 (0xfff670+8*i)) :=
    entry_sound s _ _ _ (all_entries ⟨i,hi⟩)
  refine ⟨t,steps,rfl,ra,rfl,?_,frame⟩
  refine ⟨fun i hi => (field i (by omega)).trans (h.1 i hi), ?_, ?_, ?_, ?_⟩
  · intro i hi
    have e := field (32+i) (by omega)
    simpa [show 0xffe4f0+8*(32+i)=0xffe5f0+8*i by omega,
      show 0xfff670+8*(32+i)=0xfff770+8*i by omega] using e.trans (by
      simpa [show 0xfff670+8*(32+i)=0xfff770+8*i by omega] using h.2.1 i hi)
  · intro i hi
    have e := field (64+i) (by omega)
    simpa [show 0xffe4f0+8*(64+i)=0xffe6f0+8*i by omega] using e.trans (by
      simpa [show 0xfff670+8*(64+i)=0xfff870+8*i by omega] using h.2.2.1 i hi)
  · intro i hi
    exact (frame _ (.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (h.2.2.2.1 i hi)
  · intro i hi
    exact (frame _ (.inr (by rw [bv_ofNat_toNat_of_lt (by unfold RODATA_LO; omega)]; unfold RODATA_LO; omega))).trans (h.2.2.2.2 i hi)

end ShrincsGolfCandidate.S2769.Machine.TableMove
