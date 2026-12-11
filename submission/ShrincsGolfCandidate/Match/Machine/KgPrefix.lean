import ShrincsGolfCandidate.M167_2832.Machine.RvTactic

namespace ShrincsGolfCandidate.S2769.Machine.KgPrefix

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv


set_option maxRecDepth 8000
set_option maxHeartbeats 400000

def firstCode : List (BitVec 32) := [
  0xff010113#32, 0x9b9b02b7#32, 0x38828293#32, 0x00512023#32,
  0x8e03b2b7#32, 0xa9528293#32, 0x00512223#32,
  0x4fa632b7#32, 0x00328293#32, 0x0719e337#32, 0x46330313#32, 0x1840006f#32
]

def secondCode : List (BitVec 32) := [0x00512423#32, 0x00612623#32, 0xc1cff06f#32]

shrincs_block fixA := symRun {} firstCode 0x1ab4#64 13
shrincs_block fixB := symRun {} secondCode 0x1c64#64 4

private theorem frameA (s : MachineState) (sp : s.getReg .x2 = 0xffff10#64)
    (a : Word) (h0 : a ≠ 0xffff00#64) :
    (fixA.res.toState s).getMem a = s.getMem a := by
  apply Result.toState_getMem_frame
  intro p hp
  simp only [fixA.res, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  simp only [Addr.eval, E.eval, sp]
  intro eq; rw [eq] at h0; revert h0; decide

private theorem frameB (s : MachineState) (sp : s.getReg .x2 = 0xffff00#64)
    (a : Word) (h8 : a ≠ 0xffff08#64) :
    (fixB.res.toState s).getMem a = s.getMem a := by
  apply Result.toState_getMem_frame
  intro p hp
  simp only [fixB.res, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  simp only [Addr.eval, E.eval, sp]
  intro eq; rw [eq] at h8; revert h8; decide

private theorem mergeA (old : Word) :
    replaceWord32 (replaceWord32 old 0 0x9b9b0388#32) 1 0x8e03aa95#32 = 0x8e03aa959b9b0388#64 := by
  simp only [replaceWord32]
  rw [BitVec.and_or_distrib_right, BitVec.and_assoc]
  rw [show (~~~(0xFFFFFFFF#64 <<< (0 * 32 : Nat))) &&& (~~~(0xFFFFFFFF#64 <<< (1 * 32 : Nat))) = 0#64 by decide,
    BitVec.and_zero, BitVec.zero_or]
  decide

private theorem mergeB (old : Word) :
    replaceWord32 (replaceWord32 old 0 0x4fa63003#32) 1 0x0719e463#32 = 0x0719e4634fa63003#64 := by
  simp only [replaceWord32]
  rw [BitVec.and_or_distrib_right, BitVec.and_assoc]
  rw [show (~~~(0xFFFFFFFF#64 <<< (0 * 32 : Nat))) &&& (~~~(0xFFFFFFFF#64 <<< (1 * 32 : Nat))) = 0#64 by decide,
    BitVec.and_zero, BitVec.zero_or]
  decide

private theorem oneWrite (r : Result) (s : MachineState) (a x : Word) (k : Addr) (v : E)
    (hm : r.st.mem = [(k, v)]) (ha : a = k.eval s) (hv : v.eval s = x) :
    (r.toState s).getMem a = x := by
  rw [Result.toState_getMem, hm, memEval, if_pos ha, hv]

private theorem valueA (s : MachineState) (e : E) :
    (E.bin (.st .w 4) (.bin (.st .w 0) e (.c 0xffffffff9b9b0388#64)) (.c 0xffffffff8e03aa95#64)).eval s =
    0x8e03aa959b9b0388#64 :=
  by
    simp only [E.eval, BinOp.eval, StoreKind.merge]
    rw [show (0xffffffff9b9b0388#64 : Word).truncate 32 = 0x9b9b0388#32 by decide +kernel,
      show (0xffffffff8e03aa95#64 : Word).truncate 32 = 0x8e03aa95#32 by decide +kernel]
    exact mergeA (e.eval s)

private theorem wordA (s : MachineState) (sp : s.getReg .x2 = 0xffff10#64) :
    (fixA.res.toState s).getMem 0xffff00#64 = 0x8e03aa959b9b0388#64 := by
  let e : E := .ld (.bin .add (.reg .x2) (.c 0xfffffffffffffff0#64))
  refine oneWrite fixA.res s _ _ ⟨some (.reg .x2), 0xfffffffffffffff0#64⟩ _ rfl ?_ (valueA s e)
  change 0xffff00#64 = s.getReg .x2 + 0xfffffffffffffff0#64
  rw [sp]; decide

private theorem wordB (s : MachineState) (sp : s.getReg .x2 = 0xffff00#64)
    (h5 : s.getReg .x5 = 0x4fa63003#64) (h6 : s.getReg .x6 = 0x0719e463#64) :
    (fixB.res.toState s).getMem 0xffff08#64 = 0x0719e4634fa63003#64 := by
  change (if (0xffff08#64 : Word) = s.getReg .x2 + 8#64 then
    replaceWord32 (replaceWord32 (s.getMem (s.getReg .x2 + 8#64)) 0 ((s.getReg .x5).truncate 32)) 1 ((s.getReg .x6).truncate 32)
    else s.getMem 0xffff08#64) = _
  rw [sp, h5, h6, if_pos (by decide)]
  exact mergeB _

theorem restore {image : Image}
    (h1 : CodeAt image 0x1ab4#64 firstCode) (h2 : CodeAt image 0x1c64#64 secondCode)
    (s : MachineState) (hpc : s.pc = 0x1ab4#64) (sp : s.getReg .x2 = 0xffff10#64) :
    ∃ t, Steps image s 15 15 t ∧ t.pc = 0x1088#64 ∧ t.getReg .x2 = 0xffff00#64 ∧
      (∀ a : Word, a ≠ 0xffff00#64 → a ≠ 0xffff08#64 → t.getMem a = s.getMem a) ∧
      t.getMem 0xffff00#64 = 0x8e03aa959b9b0388#64 ∧
      t.getMem 0xffff08#64 = 0x0719e4634fa63003#64 := by
  have hs := symRun_sound fixA h1 s hpc (by
    simp only [Result.obligs, fixA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, sp]
    decide)
  let v := fixA.res.toState s
  have vsp : v.getReg .x2 = 0xffff00#64 := by
    change s.getReg .x2 + 0xfffffffffffffff0#64 = _
    rw [sp]; decide
  have hv := symRun_sound fixB h2 v rfl (by
    simp only [Result.obligs, fixB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, vsp]
    decide)
  let t := fixB.res.toState v
  have hst : Steps image s 15 15 t := hs.trans hv
  have m0 : t.getMem 0xffff00#64 = 0x8e03aa959b9b0388#64 :=
    (frameB v vsp 0xffff00#64 (by decide)).trans (wordA s sp)
  have m8 : t.getMem 0xffff08#64 = 0x0719e4634fa63003#64 :=
    wordB v vsp rfl rfl
  exact ⟨t, hst, rfl, vsp,
    fun a h0 h8 => (frameB v vsp a h8).trans (frameA s sp a h0),
    m0, m8⟩

/-- The keygen-only search sentinels copy six absent bytes from the stored stream. -/
def tailCode : List (BitVec 32) := [0x03816383#32, 0x0e712a23#32, 0x0e713c23#32, 0x3890006f#32]

shrincs_block fixC := symRun {} tailCode 0x1088#64 5

private theorem tailFrame (s : MachineState) (sp : s.getReg .x2 = 0xffff00#64)
    (a : Word) (ha : a ≠ 0xfffff0#64) (hb : a ≠ 0xfffff8#64) :
    (fixC.res.toState s).getMem a = s.getMem a := by
  apply Result.toState_getMem_frame
  intro p hp
  simp only [fixC.res, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · simp only [Addr.eval, E.eval, sp]
    intro e; rw [e] at hb; revert hb; decide
  · simp only [Addr.eval, E.eval, sp]
    intro e; rw [e] at ha; revert ha; decide

private def tailSource : E := .un (.ld .wu 0) (.ld (.bin .add (.reg .x2) (.c 56#64)))

private theorem tailSourceValue (s : MachineState) (sp : s.getReg .x2 = 0xffff00#64)
    (hs : s.getMem 0xffff38#64 = 0xdf74398080808080#64) : tailSource.eval s = 0x80808080#64 := by
  change (extractWord32 (s.getMem (s.getReg .x2 + 56#64)) 0).zeroExtend 64 = _
  rw [sp, show (0xffff00#64 : Word) + 56#64 = 0xffff38#64 by decide, hs]
  decide

private theorem tailLo (s : MachineState) (sp : s.getReg .x2 = 0xffff00#64)
    (hs : s.getMem 0xffff38#64 = 0xdf74398080808080#64)
    (hl : s.getMem 0xfffff0#64 = 0x80808048#64) :
    (fixC.res.toState s).getMem 0xfffff0#64 = 0x8080808080808048#64 := by
  change (if (0xfffff0#64 : Word) = s.getReg .x2 + 248#64 then tailSource.eval s
    else if (0xfffff0#64 : Word) = s.getReg .x2 + 240#64 then
      replaceWord32 (s.getMem (s.getReg .x2 + 240#64)) 1 ((tailSource.eval s).truncate 32)
    else s.getMem 0xfffff0#64) = _
  rw [sp, if_neg (by decide), if_pos (by decide),
    show (0xffff00#64 : Word) + 240#64 = 0xfffff0#64 by decide, hl, tailSourceValue s sp hs]
  decide

private theorem tailHi (s : MachineState) (sp : s.getReg .x2 = 0xffff00#64)
    (hs : s.getMem 0xffff38#64 = 0xdf74398080808080#64) :
    (fixC.res.toState s).getMem 0xfffff8#64 = 0x80808080#64 := by
  change (if (0xfffff8#64 : Word) = s.getReg .x2 + 248#64 then tailSource.eval s
    else _) = _
  rw [sp, if_pos (by decide), tailSourceValue s sp hs]

theorem restoreTail {image : Image} (hc : CodeAt image 0x1088#64 tailCode)
    (s : MachineState) (hp : s.pc = 0x1088#64) (sp : s.getReg .x2 = 0xffff00#64)
    (hs : s.getMem 0xffff38#64 = 0xdf74398080808080#64)
    (hl : s.getMem 0xfffff0#64 = 0x80808048#64) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = 0x1c1c#64 ∧ t.getReg .x2 = 0xffff00#64 ∧
      (∀ a : Word, a ≠ 0xfffff0#64 → a ≠ 0xfffff8#64 → t.getMem a = s.getMem a) ∧
      t.getMem 0xfffff0#64 = 0x8080808080808048#64 ∧ t.getMem 0xfffff8#64 = 0x80808080#64 := by
  have hob : fixC.res.obligs s := by
    simp only [Result.obligs, fixC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, sp] <;> decide
  exact ⟨fixC.res.toState s, symRun_sound fixC hc s hp hob, rfl, sp, tailFrame s sp, tailLo s sp hs hl, tailHi s sp hs⟩

end ShrincsGolfCandidate.S2769.Machine.KgPrefix
