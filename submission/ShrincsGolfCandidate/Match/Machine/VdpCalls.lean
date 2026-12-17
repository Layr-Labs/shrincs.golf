-- Modified 2026-12-17 (Yukon, pad chain on PR 993): the verifier code behind the path core moved down by 50 words; addresses and jump words follow.
-- Modified 2026-12-17 (Yukon, path links on PR 993): the verifier code behind the path routes moved down by 164 words; addresses and jump words follow.
-- PiHiker 2026-12-16. Share verifier chain setup just before the two walk loops.
-- Modified 2026-12-16 by PiHiker. Batch row copies in groups of four.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker. Share the verifier's two WOTS loop bodies with an x1 return link.
-- Modified 2026-12-16 by PiHiker. Cost and composition for a row computed four cells at a time and a copied prefix.
import ShrincsGolfCandidate.Match.Machine.VdpRoutines

namespace ShrincsGolfCandidate.S2769.Machine.Vdp

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
open DpBoot (saved ScanRegs Apart read_away Pad CellRow scratch window runVal pad_write
  segment emit_segment spanBounds segment_length last)

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000



variable {im : Image} {a : Word} {code : List (BitVec 32)}

def addr (a : Word) (i : Nat) := a + W (4*i)

/-- The call at row position i sets the look-back distance and retained
word count, and links to the fixed row routine. -/
def Call (code : List (BitVec 32)) (a : Word) (i w p k : Nat) :=
  ∃ u v z e f g,
    code[3*i]? = some u ∧ code[3*i+1]? = some v ∧ code[3*i+2]? = some z ∧
    decodeInstruction u = some (.base (.ADDI .x12 .x11 e)) ∧
    decodeInstruction v = some (.base (.ADDI .x10 .x0 f)) ∧
    decodeInstruction z = some (.base (.JAL .x1 g)) ∧
    signExtend12 e = -W (8*widthAt w p k) ∧ signExtend12 f = W (dpSpan w p (k+1)) ∧
    addr a (3*i+2) + signExtend21 g = 0x307c ∧
    ((addr a (3*i+2) + 4#64) &&& ~~~1#64) = addr a (3*(i+1))

theorem addr_succ (a : Word) (i : Nat) : addr a i + 4#64 = addr a (i+1) := by
  rw [addr,addr,BitVec.add_assoc,Nat.mul_succ,W,W,BitVec.ofNat_add]

theorem launch {s : MachineState} {i w p k : Nat} (hc : CodeAt im a code)
    (c : Call code a i w p k) (hp : s.pc = addr a (3*i))
    (r : s.getReg .x11 = W (scratch k)) (hw : w ≤ 54) (hk : k < 11) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = 0x307c ∧
      (t.getReg .x1 &&& ~~~1#64) = addr a (3*(i+1)) ∧
      t.getReg .x9 = s.getReg .x9 ∧ t.getReg .x10 = W (dpSpan w p (k+1)) ∧
      t.getReg .x11 = W (scratch k) ∧
      t.getReg .x12 = W (scratch k - 8*widthAt w p k) ∧ ∀ q, t.getMem q = s.getMem q := by
  obtain ⟨u,v,z,e,f,g,h0,h1,h2,d0,d1,d2,se,sf,sg,back⟩ := c
  let b := (s.setReg .x12 (s.getReg .x11 + signExtend12 e)).setPC (addr a (3*i+1))
  have sb : Steps im s 1 1 b := by
    refine Steps.step ((CodeAt.fetch_at hc (3*i) u h0 s hp).trans d0) ?_ (Steps.refl _)
    unfold b
    rw [← addr_succ,← hp]
    rfl
  let l := (b.setReg .x10 (b.getReg .x0 + signExtend12 f)).setPC (addr a (3*i+2))
  have bl : Steps im b 1 1 l := by
    refine Steps.step ((CodeAt.fetch_at hc (3*i+1) v h1 b rfl).trans d1) ?_ (Steps.refl _)
    unfold l
    rw [show addr a (3*i+2) = b.pc + 4#64 from (addr_succ a (3*i+1)).symm]
    rfl
  have lt := Steps.of_jal_ra ((CodeAt.fetch_at hc (3*i+2) z h2 l rfl).trans d2)
  refine ⟨_,(sb.trans bl).trans lt,sg,back,rfl,?_,r,?_,fun _ => rfl⟩
  · change 0#64 + signExtend12 f = _
    rw [BitVec.zero_add,sf]
  · change s.getReg .x11 + signExtend12 e = _
    rw [r,se,← BitVec.sub_eq_add_neg]
    have lim : widthAt w p k ≤ 54 := by unfold widthAt;split <;> omega
    exact bv_ofNat_sub (by unfold scratch;omega) (by unfold scratch;omega)

def runCost (w p k : Nat) := 3 + setRowSteps w p k + 25 * evalQuads w p k + 1 + Bulk.cost (dpSpan w p (k+1))

theorem one_row (he : Engine im) {s : MachineState} {i w p k d : Nat}
    (hc : CodeAt im a code) (c : Call code a i w p k) (hp : s.pc = addr a (3*i))
    (r : s.getReg .x11 = W (scratch k)) (q : s.getReg .x9 = W d)
    (h : CellRow s w p k) (pad : Pad s)
    (zt : ∀ j, evalCells w p k ≤ j → j < 444 → s.getMem (W (scratch (k+1) + 8*j)) = 0#64)
    (hw : 1 < w) (lim : w ≤ 54) (hk : k < 11)
    (ad : d%8=0) (dl : 0xff4a40 ≤ d) (du : d+8*dpSpan w p (k+1) ≤ 0xffcf70) :
    ∃ t, Steps im s (runCost w p k) (runCost w p k) t ∧
      t.pc = addr a (3*(i+1)) ∧ t.getReg .x11 = W (scratch (k+1)) ∧
      t.getReg .x9 = W (d+8*dpSpan w p (k+1)) ∧
      CellRow t w p (k+1) ∧ Pad t ∧ DataAt (segment w p (k+1)) d t ∧
      MemEqOutside [(scratch (k+1),scratch (k+1)+3552),(d,d+8*dpSpan w p (k+1))] s t := by
  obtain ⟨b,sb,bp,ret,b9,b10,b11,b12,bm⟩ := launch hc c hp r lim hk
  have bv : CellRow b w p k := fun i hi => (bm _).trans (h i hi)
  have bp' : Pad b := fun k hk i hi hj => (bm _).trans (pad k hk i hi hj)
  have bz : ∀ j, evalCells w p k ≤ j → j < 444 → b.getMem (W (scratch (k+1) + 8*j)) = 0#64 :=
    fun j h1 h2 => (bm _).trans (zt j h1 h2)
  obtain ⟨u,bu,up,u1,u9,u10,u11,ur,um⟩ := evaluate he bp b11 b12 b10 bv bp' bz hw lim hk
  obtain ⟨t,ut,tp,t11,t9,td,tm⟩ :=
    emit he up u11 (u9.trans (b9.trans q)) (u10.trans b10) ur hw hk ad dl du
  rw [u1,ret] at tp
  unfold runCost
  rw [show 3 + setRowSteps w p k + 25 * evalQuads w p k + 1 + Bulk.cost (dpSpan w p (k+1)) =
    3 + (setRowSteps w p k + 25 * evalQuads w p k + 1) + Bulk.cost (dpSpan w p (k+1)) by omega]
  refine ⟨t,(sb.trans bu).trans ut,tp,t11,t9,?_,?_,td,?_⟩
  · intro i hi
    rw [read_away tm (by unfold scratch MEMORY_BYTES;omega) (.inl (by unfold scratch;omega))]
    exact ur i hi
  · intro j hj i hi hi'
    rw [read_away tm (by unfold scratch MEMORY_BYTES;omega) (.inl (by unfold scratch;omega))]
    exact pad_write bp' um j hj i hi hi'
  · intro v hv
    simp only [List.forall_mem_cons] at hv
    exact (tm v (by simpa using hv.2)).trans ((um v (by simpa using hv.1)).trans (bm v))

def chunks (w p lo : Nat) : Nat → List Byte
  | 0 => []
  | n+1 => chunks w p lo n ++ segment w p (lo+n+1)

def groupCost (w p lo : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => groupCost w p lo n + runCost w p (lo+n)

theorem chunks_pack (w p lo n : Nat) :
    dpPack w p (widths w p (lo+n)) =
      dpPack w p (widths w p lo) ++ chunks w p lo n := by
  induction n with
  | zero => rw [chunks,Nat.add_zero,List.append_nil]
  | succ n ih =>
    rw [← Nat.add_assoc,widths_succ,dpPack,widths_length,ih,chunks,← List.append_assoc]
    congr 1
    unfold DpBoot.segment DpBoot.last
    rw [widths_succ,dpRows,List.getLastD_concat]

theorem chunks_size (w p lo n : Nat) :
    8*dpStart w p (lo+n+1) = 8*dpStart w p (lo+1) + (chunks w p lo n).length := by
  have h := congrArg List.length (chunks_pack w p lo n)
  rw [List.length_append,dpPack_length,dpPack_length,widths_length,widths_length] at h
  exact h

theorem keep_data {xs : List Byte} {base : Nat} {s t : MachineState} (h : DataAt xs base s)
    (keep : ∀ x, base ≤ x.toNat → x.toNat < base+xs.length → t.getMem x = s.getMem x)
    (ub : base+xs.length ≤ MEMORY_BYTES) : DataAt xs base t := by
  intro i hi
  rw [keep]
  · exact h i hi
  · rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at ub;omega)]
    omega
  · rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at ub;omega)]
    omega

private theorem extend_frame {s u t : MachineState} {lo n d len z : Nat}
    (f : MemEqOutside [(scratch (lo+1),scratch (lo+n)+3552),(d,d+len)] s u)
    (g : MemEqOutside [(scratch (lo+n+1),scratch (lo+n+1)+3552),(d+len,d+len+z)] u t) :
    MemEqOutside [(scratch (lo+1),scratch (lo+n+1)+3552),(d,d+(len+z))] s t := by
  intro x hx
  simp at hx
  have a : scratch (lo+1) ≤ scratch (lo+n+1) := by unfold scratch;omega
  have b : scratch (lo+n)+3552 ≤ scratch (lo+n+1)+3552 := by unfold scratch;omega
  refine (g x ?_).trans (f x ?_)
  · simp only [List.forall_mem_cons]
    refine ⟨hx.1.imp_left (fun h => lt_of_lt_of_le h a),?_,by simp⟩
    rw [Nat.add_assoc]
    exact hx.2.imp_left (fun h => lt_of_lt_of_le h (Nat.le_add_right ..))
  · simp only [List.forall_mem_cons]
    refine ⟨hx.1.imp_right (fun h => le_trans b h),?_,by simp⟩
    exact hx.2.imp_right (fun h => le_trans (Nat.add_le_add_left (Nat.le_add_right ..) d) h)

private theorem older {u t : MachineState} {j r d z w p : Nat}
    (f : MemEqOutside [(scratch r,scratch r+3552),(d,d+z)] u t)
    (h : CellRow u w p j) (hj : j < r) (hr : r ≤ 11) (hd : 0xff4a40 ≤ d) :
    CellRow t w p j := by
  intro i hi
  have := f (W (scratch j + 8*i))
  rw [this]
  · exact h i hi
  · rw [List.forall_mem_cons]
    simp only [List.forall_mem_cons,W,bv_ofNat_toNat_of_lt (n := scratch j + 8*i) (by unfold scratch;omega)]
    exact ⟨Or.inl (by unfold scratch;omega),Or.inl (by unfold scratch;omega),by simp⟩

/-- All source rows remain in separate 4 KiB slots, so the last two
short-width rows can resume at the common ninth row. -/
theorem rows (he : Engine im) (hc : CodeAt im a code) {w p lo d : Nat}
    (n : Nat) {s : MachineState} (calls : ∀ i < n, Call code a i w p (lo+i))
    (hp : s.pc = a) (r : s.getReg .x11 = W (scratch lo)) (q : s.getReg .x9 = W d)
    (h : CellRow s w p lo) (pad : Pad s)
    (zt : ∀ m < n, ∀ j, evalCells w p (lo+m) ≤ j → j < 444 → s.getMem (W (scratch (lo+m+1) + 8*j)) = 0#64)
    (hw : 1 < w) (lim : w ≤ 54)
    (hk : lo+n ≤ 11) (ad : d%8=0) (dl : 0xff4a40 ≤ d)
    (du : d+(chunks w p lo n).length ≤ 0xffcf70) :
    ∃ t, Steps im s (groupCost w p lo n) (groupCost w p lo n) t ∧
      t.pc = addr a (3*n) ∧ t.getReg .x11 = W (scratch (lo+n)) ∧
      t.getReg .x9 = W (d+(chunks w p lo n).length) ∧
      (∀ j, lo ≤ j → j ≤ lo+n → CellRow t w p j) ∧ Pad t ∧ DataAt (chunks w p lo n) d t ∧
      MemEqOutside [(scratch (lo+1),scratch (lo+n)+3552),(d,d+(chunks w p lo n).length)] s t := by
  induction n with
  | zero =>
    refine ⟨s,Steps.refl _,?_,r,q,?_,pad,?_,fun _ _ => rfl⟩
    · change s.pc = a + 0#64
      rw [hp,BitVec.add_zero]
    · intro j hj hj'
      rwa [show j = lo by omega]
    · intro i hi; change 8*i < 0 at hi; omega
  | succ n ih =>
    rw [chunks,List.length_append,segment_length hw] at du
    have al : (chunks w p lo n).length%8 = 0 := by have := chunks_size w p lo n; omega
    obtain ⟨u,su,up,ur,uq,uh,uz,ut,um⟩ :=
      ih (fun i hi => calls i (by omega)) (fun m hm => zt m (by omega)) (by omega) (by omega)
    have ztn : ∀ j, evalCells w p (lo+n) ≤ j → j < 444 → u.getMem (W (scratch (lo+n+1) + 8*j)) = 0#64 := by
      intro j hj1 hj2
      have := um (W (scratch (lo+n+1) + 8*j)) (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, W]
        rw [bv_ofNat_toNat_of_lt (by unfold scratch; omega)]
        exact ⟨Or.inr (by unfold scratch; omega), Or.inl (by unfold scratch; omega)⟩)
      exact this.trans (zt n (by omega) j hj1 hj2)
    obtain ⟨t,step,tp,tr,tq,th,tz,td,tm⟩ :=
      one_row he hc (calls n (by omega)) up ur uq (uh _ (by omega) le_rfl) uz ztn hw lim (by omega)
        (by omega) (by omega) (by omega)
    have before : DataAt (chunks w p lo n) d t := by
      apply keep_data ut _ (by unfold MEMORY_BYTES;omega)
      intro x hx hx'
      apply tm
      simp [scratch]
      omega
    have b := joinData before td rfl al
    refine ⟨t,su.trans step,tp,tr,?_,?_,tz,b,?_⟩
    · rw [chunks,List.length_append,segment_length hw,← Nat.add_assoc]
      exact tq
    · intro j hj hj'
      by_cases e : j = lo+n+1
      · rwa [e]
      · exact older tm (uh j hj (by omega)) (by omega) (by omega) (by omega)
    · rw [chunks,List.length_append,segment_length hw]
      exact extend_frame um tm


end ShrincsGolfCandidate.S2769.Machine.Vdp
