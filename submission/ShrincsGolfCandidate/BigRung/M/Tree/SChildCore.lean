import ShrincsGolfCandidate.BigRung.M.Tree.SChildModel

namespace ShrincsGolfCandidate.BigRung.M.Tree.SCHILD

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.M.Lib
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (CB Reaches RegsPreserved)

def trail (w c : ℕ) (v : Value) (last : ℕ) : Option ℕ → Prog (Value × Option Value)
  | none => do let e ← walk w c 0 v last; pure (e, none)
  | some x => do let r ← walk w c 0 v (last-x); let e ← walk w c (last-x) r x; pure (e,some r)

theorem split_trail (w c : ℕ) (v : Value) (last : ℕ) (d : Option ℕ) :
    splitProg w c v last (d.getD 0) d.isSome = trail w c v last d := by
  cases d <;> simp [splitProg,trail,walk]

theorem trail_len (H : Hash) (w c : ℕ) (v : Value) (last : ℕ) (d : Option ℕ) :
    (eval H (trail w c v last d)).2.toList.length = d.isSome.toNat := by cases d <;> simp [trail]

theorem chain_trail (p : Params) (g c : ℕ) : p.chain g c = (do
    let v ← chainStart (p.af 6 g) c p.sk; trail (p.af 7 g) c v 31 (p.cd g c)) := by
  unfold Params.chain Spec.chain; cases p.cd g c <;> rfl

theorem group_trail (wg : ℕ) (v : Value) (d : Option ℕ) : groupChain wg v 16 d = trail wg 0 v 15 d := by cases d <;> rfl

def coreRegs : List Reg := [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x17,.x28,.x29,.x30,.x31]

theorem core {image : Image} {group : Bool} {last : ℕ} (D : DigitBlocks image group) (B : SplitBlocks image last)
    (eq : D.entry + (if group then 12 else 16) = B.entry) (H : Hash) (p : Params) (s : MachineState)
    (d : Option ℕ) {g c chain w i : ℕ} {v : Value} (pc : s.pc = D.entry) (hg : g < 7) (hc : c < 4)
    (rg : s.getReg .x25 = word g) (rc : group = false → s.getReg .x26 = word c)
    (flag : s.getReg .x16 = word d.isSome.toNat) (start : s.getReg .x17 = 0)
    (digit : (if d.isSome then (s.getByte (word (1392+4*g+(if group then 3 else c)))).setWidth 64 else 0) = word (d.getD 0))
    (buf : cbWords s = buffer w chain 0 v) (hw : w < 2^64) (hchain : chain < 256) (hd : d.getD 0 ≤ last)
    (hl : last < 256) (hi : i ≤ 28) (rs : s.getReg .x14 = word (p.slotAt i)) (rb : s.getReg .x15 = word (p.bitAt i)) :
    ∃ t, Reaches H image s t (15+15*last+(if group then 20 else 21)*d.isSome.toNat)
      (15+144*last+(if group then 20 else 21)*d.isSome.toNat) (qtrace H (trail w chain v last d)) ∧
      t.pc = B.entry + 36 ∧ cbWords t = buffer w chain last (eval H (trail w chain v last d)).1 ∧
      t.getReg .x14 = word (p.slotAt (i+d.isSome.toNat)) ∧ t.getReg .x15 = word (p.bitAt (i+d.isSome.toNat)) ∧
      RegsPreserved s t coreRegs ∧ Effect CB.contains p i (eval H (trail w chain v last d)).2.toList s t := by
  obtain ⟨f, read, fp, dist, fr, fm⟩ := readDigit D s d.isSome pc hg hc rg rc flag start
  obtain ⟨t,run,tp,tc,ts,tb,tr,tm⟩ := runSplit B H f d.isSome (fp.trans eq) hl hw hchain hd (dist.trans digit)
    ((fr _ (by decide)).trans flag) ((fr _ (by decide)).trans rs) ((fr _ (by decide)).trans rb) (p.slotsOk i hi)
    (by have := p.bitsOk; unfold Params.bitAt; omega) ((cb_congr fm).trans buf)
  rw [split_trail] at run tc
  refine ⟨t, ((Reaches.of_steps read).trans run).of_eq (by cases group <;> simp <;> omega) (by cases group <;> simp <;> omega) rfl,
    tp,tc, ?_, ?_, widen (fr.trans tr) (by decide), ?_⟩
  · rw [ts]; congr 1; unfold Params.slotAt; omega
  · rw [tb]; congr 1; unfold Params.bitAt; omega
  · intro a ha; rw [tm a ha,fm]; cases d <;> simp [trail,optSave,writes]

end ShrincsGolfCandidate.BigRung.M.Tree.SCHILD

#print axioms ShrincsGolfCandidate.BigRung.M.Tree.SCHILD.core
