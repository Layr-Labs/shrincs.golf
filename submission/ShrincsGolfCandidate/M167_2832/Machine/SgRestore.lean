import ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs

/-!
# The shared register restore of the sign program (`SgRestore.lean`)

Seven routines end with `t0 := sp + frame` and a jump into `CODE_restore`, which loads `s11` down to `ra` (a routine enters
at its own highest register), moves `t0` to `sp` and returns. For each routine, `rst*Blk` is a straight-line block with
the same effect, and `rst*_steps` runs the real code to the state of that block, at the final return.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgRestore

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base

private def rstFrom4 : List (BitVec 32) := (CODE_restore.drop 9).take 5
shrincs_block rstFrom4Sym := symRun {} rstFrom4 0x1000#64 8
private def rstFrom7 : List (BitVec 32) := (CODE_restore.drop 6).take 8
shrincs_block rstFrom7Sym := symRun {} rstFrom7 0x1000#64 11
private def rstFrom9 : List (BitVec 32) := (CODE_restore.drop 4).take 10
shrincs_block rstFrom9Sym := symRun {} rstFrom9 0x1000#64 13
private def rstFrom10 : List (BitVec 32) := (CODE_restore.drop 3).take 11
shrincs_block rstFrom10Sym := symRun {} rstFrom10 0x1000#64 14
private def rstFrom13 : List (BitVec 32) := (CODE_restore.drop 0).take 14
shrincs_block rstFrom13Sym := symRun {} rstFrom13 0x1000#64 17

/-- Two symbolic final states agree when their registers and memory do. -/
theorem rst_state_eq {s : MachineState} {a b c : SymState} {p q q' : Word} (hq : q = q')
    (hr : ∀ r, r ≠ .x0 → (a.regs.get r).eval (b.toState s p) = (c.regs.get r).eval s)
    (hma : a.mem = []) (hmb : b.mem = []) (hmc : c.mem = []) :
    a.toState (b.toState s p) q = c.toState s q' := by
  subst hq
  simp only [SymState.toState, hma, hmb, hmc, memEval]
  congr 1
  funext r
  by_cases h : r = .x0
  · simp [h]
  · rw [if_neg h, if_neg h]
    have := hr r h
    simpa only [SymState.toState, hmb, memEval] using this

theorem rst_state_eq2 {s : MachineState} {a b c d : SymState} {p p' q q' : Word} (hq : q = q')
    (hr : ∀ r, r ≠ .x0 → (a.regs.get r).eval (b.toState s p) = (c.regs.get r).eval (d.toState s p'))
    (hma : a.mem = []) (hmb : b.mem = []) (hmc : c.mem = []) (hmd : d.mem = []) :
    a.toState (b.toState s p) q = c.toState (d.toState s p') q' := by
  subst hq
  simp only [SymState.toState, hma, hmb, hmc, hmd, memEval]
  congr 1
  funext r
  by_cases h : r = .x0
  · simp [h]
  · rw [if_neg h, if_neg h]
    have := hr r h
    simpa only [SymState.toState, hmb, hmd, memEval] using this

/-! ### `ht_leaf`: 9 registers, frame 128 -/

def rstLeafSite : List (BitVec 32) := (CODE_ht_leaf.drop 105).take 4
shrincs_block rstLeafSiteSym := symRun {} rstLeafSite 0x1000#64 8
def rstLeafBlk : List (BitVec 32) := [0x08010293#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x04813c03#32, 0x06013d83#32, 0x08010113#32]
shrincs_block rstLeafSym := symRun {} rstLeafBlk 0x1000#64 15

theorem rstLeaf_steps {image : Image} {pc R : Word} (hs : CodeAt image pc rstLeafSite) (hr : CodeAt image R CODE_restore)
    (tgt : 0x25a8#64 + (pc - 0x1000#64) = R + BitVec.ofNat 64 (4 * 6)) (s : MachineState) (hpc : s.pc = pc) (ho : rstLeafSym.res.obligs s) :
    Steps image s 12 12 (rstLeafSym.res.st.toState s (R + 0x38#64)) := by
  obtain ⟨o8, o7, o6, o5, o4, o3, o2, o1, o0⟩ := ho
  let u := rstLeafSiteSym.res.st.toState s (rstLeafSiteSym.res.pc.eval s + (pc - 0x1000#64))
  have h1 : Steps image s 4 4 u := symRun_reloc rstLeafSiteSym rfl hs s hpc ⟨o8, o7⟩
  have h2 := symRun_reloc rstFrom7Sym rfl (CodeAt.sub hr 6 8 (by decide)) u tgt ⟨o0, o1, o2, o3, o4, o5, o6⟩
  have hq : rstFrom7Sym.res.pc.eval u + (R + BitVec.ofNat 64 (4 * 6) - 0x1000#64) = R + 0x38#64 :=
    bv_reloc_off R (BitVec.ofNat 64 (4 * 6)) 0x1020#64 0x38#64 (by decide)
  have e : rstFrom7Sym.res.st.toState u _ = rstLeafSym.res.st.toState s _ :=
    rst_state_eq hq (fun r _ => by cases r <;> rfl) rfl rfl rfl
  rw [← e]
  exact h1.trans h2

/-! ### `build_l3_heap`: 7 registers, frame 64 -/

def rstHeapSite : List (BitVec 32) := (CODE_build_l3_heap.drop 82).take 2
shrincs_block rstHeapSiteSym := symRun {} rstHeapSite 0x1000#64 6
def rstHeapBlk : List (BitVec 32) := [0x04010293#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x04010113#32]
shrincs_block rstHeapSym := symRun {} rstHeapBlk 0x1000#64 13

theorem rstHeap_steps {image : Image} {pc R : Word} (hs : CodeAt image pc rstHeapSite) (hr : CodeAt image R CODE_restore)
    (tgt : 0x2254#64 + (pc - 0x1000#64) = R + BitVec.ofNat 64 (4 * 6)) (s : MachineState) (hpc : s.pc = pc) (ho : rstHeapSym.res.obligs s) :
    Steps image s 10 10 (rstHeapSym.res.st.toState s (R + 0x38#64)) := by
  obtain ⟨o6, o5, o4, o3, o2, o1, o0⟩ := ho
  let u := rstHeapSiteSym.res.st.toState s (rstHeapSiteSym.res.pc.eval s + (pc - 0x1000#64))
  have h1 : Steps image s 2 2 u := symRun_reloc rstHeapSiteSym rfl hs s hpc trivial
  have h2 := symRun_reloc rstFrom7Sym rfl (CodeAt.sub hr 6 8 (by decide)) u tgt ⟨o0, o1, o2, o3, o4, o5, o6⟩
  have hq : rstFrom7Sym.res.pc.eval u + (R + BitVec.ofNat 64 (4 * 6) - 0x1000#64) = R + 0x38#64 :=
    bv_reloc_off R (BitVec.ofNat 64 (4 * 6)) 0x1020#64 0x38#64 (by decide)
  have e : rstFrom7Sym.res.st.toState u _ = rstHeapSym.res.st.toState s _ :=
    rst_state_eq hq (fun r _ => by cases r <;> rfl) rfl rfl rfl
  rw [← e]
  exact h1.trans h2

/-! ### `bgs_build_owner`: 13 registers, frame 144 -/

def rstOwnerSite : List (BitVec 32) := (CODE_bgs_build_owner.drop 274).take 2
shrincs_block rstOwnerSiteSym := symRun {} rstOwnerSite 0x1000#64 6
def rstOwnerBlk : List (BitVec 32) := [0x09010293#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x04813c03#32, 0x05013c83#32, 0x05813d03#32, 0x06013d83#32, 0x09010113#32]
shrincs_block rstOwnerSym := symRun {} rstOwnerBlk 0x1000#64 19

theorem rstOwner_steps {image : Image} {pc R : Word} (hs : CodeAt image pc rstOwnerSite) (hr : CodeAt image R CODE_restore)
    (tgt : 0x14c8#64 + (pc - 0x1000#64) = R + BitVec.ofNat 64 (4 * 0)) (s : MachineState) (hpc : s.pc = pc) (ho : rstOwnerSym.res.obligs s) :
    Steps image s 16 16 (rstOwnerSym.res.st.toState s (R + 0x38#64)) := by
  obtain ⟨o12, o11, o10, o9, o8, o7, o6, o5, o4, o3, o2, o1, o0⟩ := ho
  let u := rstOwnerSiteSym.res.st.toState s (rstOwnerSiteSym.res.pc.eval s + (pc - 0x1000#64))
  have h1 : Steps image s 2 2 u := symRun_reloc rstOwnerSiteSym rfl hs s hpc trivial
  have h2 := symRun_reloc rstFrom13Sym rfl (CodeAt.sub hr 0 14 (by decide)) u tgt ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12⟩
  have hq : rstFrom13Sym.res.pc.eval u + (R + BitVec.ofNat 64 (4 * 0) - 0x1000#64) = R + 0x38#64 :=
    bv_reloc_off R (BitVec.ofNat 64 (4 * 0)) 0x1038#64 0x38#64 (by decide)
  have e : rstFrom13Sym.res.st.toState u _ = rstOwnerSym.res.st.toState s _ :=
    rst_state_eq hq (fun r _ => by cases r <;> rfl) rfl rfl rfl
  rw [← e]
  exact h1.trans h2

/-! ### `bgs_sign`: 10 registers, frame 80 -/

def rstBgsSite : List (BitVec 32) := (CODE_bgs_sign.drop 166).take 2
shrincs_block rstBgsSiteSym := symRun {} rstBgsSite 0x1000#64 6
def rstBgsABlk : List (BitVec 32) := [0x05010293#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32]
shrincs_block rstBgsASym := symRun {} rstBgsABlk 0x1000#64 10
def rstBgsBBlk : List (BitVec 32) := [0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x04813c03#32, 0x05010113#32]
shrincs_block rstBgsBSym := symRun {} rstBgsBBlk 0x1000#64 10

theorem rstBgs_steps {image : Image} {pc R : Word} (hs : CodeAt image pc rstBgsSite) (hr : CodeAt image R CODE_restore)
    (tgt : 0x1234#64 + (pc - 0x1000#64) = R + BitVec.ofNat 64 (4 * 3)) (s : MachineState) (hpc : s.pc = pc) (p : Word) (hoA : rstBgsASym.res.obligs s) (hoB : rstBgsBSym.res.obligs (rstBgsASym.res.st.toState s p)) :
    Steps image s 13 13 (rstBgsBSym.res.st.toState (rstBgsASym.res.st.toState s p) (R + 0x38#64)) := by
  obtain ⟨o4, o3, o2, o1, o0⟩ := hoA
  obtain ⟨o9, o8, o7, o6, o5⟩ := hoB
  let u := rstBgsSiteSym.res.st.toState s (rstBgsSiteSym.res.pc.eval s + (pc - 0x1000#64))
  have h1 : Steps image s 2 2 u := symRun_reloc rstBgsSiteSym rfl hs s hpc trivial
  have h2 := symRun_reloc rstFrom10Sym rfl (CodeAt.sub hr 3 11 (by decide)) u tgt ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9⟩
  have hq : rstFrom10Sym.res.pc.eval u + (R + BitVec.ofNat 64 (4 * 3) - 0x1000#64) = R + 0x38#64 :=
    bv_reloc_off R (BitVec.ofNat 64 (4 * 3)) 0x102c#64 0x38#64 (by decide)
  have e : rstFrom10Sym.res.st.toState u _ = rstBgsBSym.res.st.toState (rstBgsASym.res.st.toState s p) _ :=
    rst_state_eq2 hq (fun r _ => by cases r <;> rfl) rfl rfl rfl rfl
  rw [← e]
  exact h1.trans h2

/-! ### `ht_subtree`: 4 registers, frame 64 -/

def rstSubSite : List (BitVec 32) := (CODE_ht_subtree.drop 82).take 2
shrincs_block rstSubSiteSym := symRun {} rstSubSite 0x1000#64 6
def rstSubBlk : List (BitVec 32) := [0x04010293#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x04010113#32]
shrincs_block rstSubSym := symRun {} rstSubBlk 0x1000#64 10

theorem rstSub_steps {image : Image} {pc R : Word} (hs : CodeAt image pc rstSubSite) (hr : CodeAt image R CODE_restore)
    (tgt : 0x10fc#64 + (pc - 0x1000#64) = R + BitVec.ofNat 64 (4 * 9)) (s : MachineState) (hpc : s.pc = pc) (ho : rstSubSym.res.obligs s) :
    Steps image s 7 7 (rstSubSym.res.st.toState s (R + 0x38#64)) := by
  obtain ⟨o3, o2, o1, o0⟩ := ho
  let u := rstSubSiteSym.res.st.toState s (rstSubSiteSym.res.pc.eval s + (pc - 0x1000#64))
  have h1 : Steps image s 2 2 u := symRun_reloc rstSubSiteSym rfl hs s hpc trivial
  have h2 := symRun_reloc rstFrom4Sym rfl (CodeAt.sub hr 9 5 (by decide)) u tgt ⟨o0, o1, o2, o3⟩
  have hq : rstFrom4Sym.res.pc.eval u + (R + BitVec.ofNat 64 (4 * 9) - 0x1000#64) = R + 0x38#64 :=
    bv_reloc_off R (BitVec.ofNat 64 (4 * 9)) 0x1014#64 0x38#64 (by decide)
  have e : rstFrom4Sym.res.st.toState u _ = rstSubSym.res.st.toState s _ :=
    rst_state_eq hq (fun r _ => by cases r <;> rfl) rfl rfl rfl
  rw [← e]
  exact h1.trans h2

/-! ### `ht_sign`: 13 registers, frame 192 -/

def rstHtSite : List (BitVec 32) := (CODE_ht_sign.drop 241).take 2
shrincs_block rstHtSiteSym := symRun {} rstHtSite 0x1000#64 6
def rstHtABlk : List (BitVec 32) := [0x0c010293#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32]
shrincs_block rstHtASym := symRun {} rstHtABlk 0x1000#64 12
def rstHtBBlk : List (BitVec 32) := [0x03813b03#32, 0x04013b83#32, 0x04813c03#32, 0x05013c83#32, 0x05813d03#32, 0x06013d83#32, 0x0c010113#32]
shrincs_block rstHtBSym := symRun {} rstHtBBlk 0x1000#64 11

theorem rstHt_steps {image : Image} {pc R : Word} (hs : CodeAt image pc rstHtSite) (hr : CodeAt image R CODE_restore)
    (tgt : 0xba0#64 + (pc - 0x1000#64) = R + BitVec.ofNat 64 (4 * 0)) (s : MachineState) (hpc : s.pc = pc) (p : Word) (hoA : rstHtASym.res.obligs s) (hoB : rstHtBSym.res.obligs (rstHtASym.res.st.toState s p)) :
    Steps image s 16 16 (rstHtBSym.res.st.toState (rstHtASym.res.st.toState s p) (R + 0x38#64)) := by
  obtain ⟨o6, o5, o4, o3, o2, o1, o0⟩ := hoA
  obtain ⟨o12, o11, o10, o9, o8, o7⟩ := hoB
  let u := rstHtSiteSym.res.st.toState s (rstHtSiteSym.res.pc.eval s + (pc - 0x1000#64))
  have h1 : Steps image s 2 2 u := symRun_reloc rstHtSiteSym rfl hs s hpc trivial
  have h2 := symRun_reloc rstFrom13Sym rfl (CodeAt.sub hr 0 14 (by decide)) u tgt ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12⟩
  have hq : rstFrom13Sym.res.pc.eval u + (R + BitVec.ofNat 64 (4 * 0) - 0x1000#64) = R + 0x38#64 :=
    bv_reloc_off R (BitVec.ofNat 64 (4 * 0)) 0x1038#64 0x38#64 (by decide)
  have e : rstFrom13Sym.res.st.toState u _ = rstHtBSym.res.st.toState (rstHtASym.res.st.toState s p) _ :=
    rst_state_eq2 hq (fun r _ => by cases r <;> rfl) rfl rfl rfl rfl
  rw [← e]
  exact h1.trans h2

/-! ### `pack_sig`: 9 registers, frame 80 -/

def rstPackSite : List (BitVec 32) := (CODE_pack_sig.drop 225).take 2
shrincs_block rstPackSiteSym := symRun {} rstPackSite 0x1000#64 6
def rstPackBlk : List (BitVec 32) := [0x05010293#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x05010113#32]
shrincs_block rstPackSym := symRun {} rstPackBlk 0x1000#64 15

theorem rstPack_steps {image : Image} {pc R : Word} (hs : CodeAt image pc rstPackSite) (hr : CodeAt image R CODE_restore)
    (tgt : 0x824#64 + (pc - 0x1000#64) = R + BitVec.ofNat 64 (4 * 4)) (s : MachineState) (hpc : s.pc = pc) (ho : rstPackSym.res.obligs s) :
    Steps image s 12 12 (rstPackSym.res.st.toState s (R + 0x38#64)) := by
  obtain ⟨o8, o7, o6, o5, o4, o3, o2, o1, o0⟩ := ho
  let u := rstPackSiteSym.res.st.toState s (rstPackSiteSym.res.pc.eval s + (pc - 0x1000#64))
  have h1 : Steps image s 2 2 u := symRun_reloc rstPackSiteSym rfl hs s hpc trivial
  have h2 := symRun_reloc rstFrom9Sym rfl (CodeAt.sub hr 4 10 (by decide)) u tgt ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8⟩
  have hq : rstFrom9Sym.res.pc.eval u + (R + BitVec.ofNat 64 (4 * 4) - 0x1000#64) = R + 0x38#64 :=
    bv_reloc_off R (BitVec.ofNat 64 (4 * 4)) 0x1028#64 0x38#64 (by decide)
  have e : rstFrom9Sym.res.st.toState u _ = rstPackSym.res.st.toState s _ :=
    rst_state_eq hq (fun r _ => by cases r <;> rfl) rfl rfl rfl
  rw [← e]
  exact h1.trans h2

end ShrincsGolfCandidate.M167_2832.Machine.SgRestore
