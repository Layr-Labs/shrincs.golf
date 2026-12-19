-- Modified 2026-12-18 (Yukon, V-r: the quad loop stops at the first zero fourth sum; idea: sharpbound, PR 1010, submission aae8d763-6749-40e8-bedc-5e2662638915, implemented from its note only): a row call costs `quadCost w p k + 11` + the copy; every row and group lemma takes `Zero` for the rows it writes (`zero_keep`).
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): a row call costs 2,676 + the copy (was 2,786): the quad loop stops at an end pointer; `evaluate_regs` takes `QuadRegs`.
-- Modified 2026-12-17 by ty-perbole. Relink verifier helpers, fold and startup after sharing path routes.
-- Modified 2026-12-16 by ty-perbole. Count plain and table pairs, join parity paths.
-- Modified 2026-12-16 by ty-perbole. Adapt Sikloon-btc PR 994 (9a7f6b94) path schedules to a shorter fold and packed startup.
-- Modified 2026-12-16. Count the mask loop and share the pair-output routines.
-- Modified 2026-12-16. Share the indexed verifier-chain loads and setup, then relocate startup.
-- Modified 2026-12-16. Rebase prasincs PR 992 boot loops on PiHiker PR 993 key generation and short verifier.
-- Modified 2026-12-16. Rebase prasincs PR 992 P3/P4 verifier loops onto Sikloon-btc PR 991 and adjust handoff, cycle counts and size.
-- Modified 2026-12-16 (Yukon, digit calls): the verifier code behind the suffix groups moved down by 122 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, scan loop): the verifier code behind the long-division scan moved down by 210 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, limb loop): the verifier code behind the suffix limb copy moved down by 250 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, group loop): the verifier code behind the suffix groups moved down by 580 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, link P4): constant-step loop for the width-43 row table; base Yukon link P3 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link P3): verifier row-call block as counted loops; base Yukon link P2 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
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
    addr a (3*i+2) + signExtend21 g = 0x309c ∧
    ((addr a (3*i+2) + 4#64) &&& ~~~1#64) = addr a (3*(i+1))

theorem addr_succ (a : Word) (i : Nat) : addr a i + 4#64 = addr a (i+1) := by
  rw [addr,addr,BitVec.add_assoc,Nat.mul_succ,W,W,BitVec.ofNat_add]

theorem launch {s : MachineState} {i w p k : Nat} (hc : CodeAt im a code)
    (c : Call code a i w p k) (hp : s.pc = addr a (3*i))
    (r : s.getReg .x11 = W (scratch k)) (hw : w ≤ 54) (hk : k < 11) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = 0x309c ∧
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

def runCost (w p k : Nat) := quadCost w p k + 11 + Bulk.cost (dpSpan w p (k+1))

theorem one_row (he : Engine im) {s : MachineState} {i w p k d : Nat}
    (hc : CodeAt im a code) (c : Call code a i w p k) (hp : s.pc = addr a (3*i))
    (r : s.getReg .x11 = W (scratch k)) (q : s.getReg .x9 = W d)
    (h : CellRow s w p k) (pad : Pad s) (z : Zero s (k+1) (4*quads w p k))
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
  obtain ⟨u,bu,up,u1,u9,u10,u11,ur,um⟩ := evaluate he bp b11 b12 bv bp' (fun i h1 h2 => (bm _).trans (z i h1 h2)) hw lim hk
  obtain ⟨t,ut,tp,t11,t9,td,tm⟩ :=
    emit he up u11 (u9.trans (b9.trans q)) (u10.trans b10) ur hw hk ad dl du
  rw [u1,ret] at tp
  unfold runCost
  rw [show quadCost w p k + 11 + Bulk.cost (dpSpan w p (k+1))=3+(quadCost w p k+8)+Bulk.cost (dpSpan w p (k+1)) by omega]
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

/-- Yukon V-r: a later row's zero tail survives the rows before it. -/
theorem zero_keep {s t : MachineState} {m L lo n d len : Nat} (z : Zero s m L)
    (f : MemEqOutside [(scratch (lo+1),scratch (lo+n)+3552),(d,d+len)] s t)
    (hm : lo+n < m) (hm' : m ≤ 11) (hd : 0xff4a40 ≤ d) : Zero t m L := by
  intro i h1 h2
  have := f (W (scratch m + 8*i))
  rw [this]
  · exact z i h1 h2
  · simp only [List.forall_mem_cons,W,bv_ofNat_toNat_of_lt (n := scratch m + 8*i) (by unfold scratch;omega)]
    exact ⟨Or.inr (by unfold scratch;omega),Or.inl (by unfold scratch;omega),by simp⟩

/-- All source rows remain in separate 4 KiB slots, so the last two
short-width rows can resume at the common ninth row. -/
theorem rows (he : Engine im) (hc : CodeAt im a code) {w p lo d : Nat}
    (n : Nat) {s : MachineState} (calls : ∀ i < n, Call code a i w p (lo+i))
    (hp : s.pc = a) (r : s.getReg .x11 = W (scratch lo)) (q : s.getReg .x9 = W d)
    (h : CellRow s w p lo) (pad : Pad s)
    (zs : ∀ j < n, Zero s (lo+j+1) (4*quads w p (lo+j))) (hw : 1 < w) (lim : w ≤ 54)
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
      ih (fun i hi => calls i (by omega)) (fun j hj => zs j (by omega)) (by omega) (by omega)
    obtain ⟨t,step,tp,tr,tq,th,tz,td,tm⟩ :=
      one_row he hc (calls n (by omega)) up ur uq (uh _ (by omega) le_rfl) uz
        (zero_keep (zs n (by omega)) um (by omega) (by omega) dl) hw lim (by omega)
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


/-! ## Link P3: register frames and the counted row loop -/

/-- Registers the row routine at 0x309c may change before it reaches 0x30b8. -/
def rowUsed : List Reg := [.x3,.x5,.x6,.x8,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x18,.x19,.x20,.x21]

/-- `evaluate` with the full register frame. -/
theorem evaluate_regs (hc : Engine im) {s : MachineState} {w p k : Nat}
    (hp : s.pc = 0x309c) (ha : s.getReg .x11 = W (scratch k))
    (hb : s.getReg .x12 = W (scratch k - 8*widthAt w p k))
    (h : CellRow s w p k) (pad : Pad s) (z : Zero s (k+1) (4*quads w p k))
    (hw : 1 < w) (lim : w ≤ 54) (hk : k < 11) :
    ∃ t, Steps im s (quadCost w p k + 8) (quadCost w p k + 8) t ∧ t.pc = 0x30b8 ∧
      t.getReg .x1 = s.getReg .x1 ∧
      t.getReg .x9 = s.getReg .x9 ∧ t.getReg .x11 = W (scratch (k+1)) ∧
      RegsPreserved rowUsed s t ∧
      CellRow t w p (k+1) ∧ MemEqOutside [(scratch (k+1),scratch (k+1)+3552)] s t := by
  have st := symRun_sound setRowBlock hc.row s hp trivial
  let u := setRowBlock.res.toState s
  have e : s.getReg .x11 + 4096#64 = W (scratch (k+1)) := by rw [ha,next_scratch]
  have f : u.getReg .x14 = W (scratch k+3552) := by
    change s.getReg .x11 + 3552#64 = _
    rw [ha]
    exact bv_ofNat_add _ 3552
  have ur : QuadRegs u (scratch k) (scratch k - 8*widthAt w p k) (scratch (k+1)) (scratch k+3552) 0 :=
    ⟨ha,hb,e,f,rfl⟩
  have upr : RegsPreserved rowUsed s u := SymState.regsPreserved rfl s _
  have u3 : u.getReg .x3 = 0x30b8 := rfl
  have hu : CellRow u w p k := fun i hi => h i hi
  have pu : Pad u := fun k hk j h1 h2 => pad k hk j h1 h2
  obtain ⟨v,uv,vp,vr,vw,vm⟩ := build_row hc.scan (rfl : u.pc = 0x3034) ur hu pu
    (fun i h1 h2 => z i h1 h2) hw lim hk
  have ret := symRun_sound exitScanBlock hc.exit v vp trivial
  have e1 : exitScanBlock.res.steps = 1 := rfl
  have e2 : exitScanBlock.res.cycles = 1 := rfl
  rw [e1,e2] at ret
  have e3 : setRowBlock.res.steps = 7 := rfl
  have e4 : setRowBlock.res.cycles = 7 := rfl
  rw [e3,e4] at st
  have rpr : RegsPreserved rowUsed v (exitScanBlock.res.toState v) :=
    SymState.regsPreserved rfl v _
  have all : RegsPreserved rowUsed s (exitScanBlock.res.toState v) :=
    (upr.trans (vr.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans rpr
      (fun _ h => h) (fun _ h => h)
  refine ⟨_,Steps.of_eq ((st.trans uv).trans ret) (by omega) (by omega),?_,all .x1 (by decide),all .x9 (by decide),
    (vr .x11 (by decide)).trans e,all,fun i hi => vw i hi,fun q hq => vm q hq⟩
  change v.getReg .x3 &&& ~~~1#64 = _
  rw [vr .x3 (by decide),u3]
  rfl

/-- `emit` with the full register frame. -/
theorem emit_regs (hc : Engine im) {s : MachineState} {w p k d : Nat}
    (hp : s.pc = 0x30b8) (ha : s.getReg .x11 = W (scratch k))
    (hd : s.getReg .x9 = W d) (hn : s.getReg .x10 = W (dpSpan w p k))
    (h : CellRow s w p k) (hw : 1 < w) (hk : k ≤ 11)
    (ad : d%8=0) (dl : 0xff4a40 ≤ d) (du : d+8*dpSpan w p k ≤ 0xffcf70) :
    ∃ t, Steps im s (Bulk.cost (dpSpan w p k)) (Bulk.cost (dpSpan w p k)) t ∧
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ t.getReg .x11 = W (scratch k) ∧
      t.getReg .x9 = W (d+8*dpSpan w p k) ∧ RegsPreserved Bulk.used s t ∧
      DataAt (segment w p k) d t ∧ MemEqOutside [(d,d+8*dpSpan w p k)] s t := by
  have load := symRun_sound takeRowBlock hc.take s hp trivial
  let u := takeRowBlock.res.toState s
  have upr : RegsPreserved Bulk.used s u := SymState.regsPreserved rfl s _
  obtain ⟨hn1,hn2⟩ := spanBounds w p k
  obtain ⟨v,uv,vp,vr,v1,v11,v9,vw,vm⟩ := Bulk.copy_run hc.bulk hc.copy (dpSpan w p k)
    (s:=u) (a:=scratch k) (d:=d) rfl ha hd hn hn1 (by unfold scratch;omega)
    ad (by unfold scratch MEMORY_BYTES;omega) (by unfold MEMORY_BYTES;omega)
    (.inl (by unfold scratch;omega))
  have done := symRun_sound copyExitBlock hc.done v vp trivial
  have dpr : RegsPreserved Bulk.used v (copyExitBlock.res.toState v) :=
    SymState.regsPreserved rfl v _
  have run := (load.trans uv).trans done
  let n := dpSpan w p k
  have eq : 1+(3+(12*((n-1)/4)+1+6*((n-1)%4+1)))+1 = Bulk.cost n := by
    unfold Bulk.cost;omega
  change Steps im s (1+(3+(12*((n-1)/4)+1+6*((n-1)%4+1)))+1)
    (1+(3+(12*((n-1)/4)+1+6*((n-1)%4+1)))+1) _ at run
  rw [eq] at run
  refine ⟨_,run,?_,v11.trans ha,v9,
    (upr.trans vr (fun _ h => h) (fun _ h => h)).trans dpr (fun _ h => h) (fun _ h => h),
    ?_,fun q hq => vm q hq⟩
  · change v.getReg .x1 &&& ~~~1#64 = _
    rw [v1]; rfl
  · exact emit_segment hw (fun i hi => (vw i hi).trans (h i (by omega)))

/-! ## Counted row loop

`loop: addi x12,x11,E ; addi x10,x22,0 ; jal x1,0x309c ; add x22,x22,x23 ; sub x23,x24,x23 ;
bne x22,x25,loop`. The row routine clobbers x5..x10, so x22 holds the retained word count of the
next row, x23 the next increment, x24 the sum of the two alternating increments and x25 the count
after the last looped row. -/

def stepCode : List (BitVec 32) := [0x017b0b33#32, 0x417c0bb3#32, 0xff9b16e3#32]
shrincs_block stepBlock := symRun {} stepCode 0x1000#64 4

theorem step_indep : allPcIndep stepCode = true := by decide

/-- The alternating increment: v, c-v, v, c-v, ... -/
def tog (v c i : Nat) : Nat := if i % 2 = 0 then v else c - v

theorem tog_succ {v c : Nat} (h : v ≤ c) (i : Nat) : tog v c (i+1) = c - tog v c i := by
  unfold tog
  split <;> split <;> omega

theorem tog_le {v c : Nat} (h : v ≤ c) (i : Nat) : tog v c i ≤ c := by
  unfold tog
  split <;> omega

def loopCost (w p k : Nat) := runCost w p k + 3

private theorem bv_ne {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    W x = W y ↔ x = y := by
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    rwa [W,W,bv_ofNat_toNat_of_lt hx,bv_ofNat_toNat_of_lt hy] at this
  · intro e
    rw [e]

theorem loop_row (he : Engine im) {c0 c1 c2 : BitVec 32} {e f : BitVec 12} {g : BitVec 21} {wd : Nat}
    (hc : CodeAt im a (c0 :: c1 :: c2 :: stepCode))
    (d0 : decodeInstruction c0 = some (.base (.ADDI .x12 .x11 e)))
    (d1 : decodeInstruction c1 = some (.base (.ADDI .x10 .x22 f)))
    (d2 : decodeInstruction c2 = some (.base (.JAL .x1 g)))
    (se : signExtend12 e = -W (8*wd)) (sf : signExtend12 f = 0#64)
    (sg : addr a 2 + signExtend21 g = 0x309c)
    (back : ((addr a 2 + 4#64) &&& ~~~1#64) = addr a 3)
    {s : MachineState} {w p k d v c L : Nat}
    (hp : s.pc = addr a 0) (r : s.getReg .x11 = W (scratch k)) (q : s.getReg .x9 = W d)
    (hn : s.getReg .x22 = W (dpSpan w p (k+1))) (h6 : s.getReg .x23 = W v)
    (h7 : s.getReg .x24 = W c) (h5 : s.getReg .x25 = W L) (hwd : widthAt w p k = wd)
    (h : CellRow s w p k) (pad : Pad s) (z : Zero s (k+1) (4*quads w p k))
    (hw : 1 < w) (lim : w ≤ 54) (hk : k < 11)
    (ad : d%8=0) (dl : 0xff4a40 ≤ d) (dh : d+8*dpSpan w p (k+1) ≤ 0xffcf70)
    (vc : v ≤ c) (cb : c ≤ 2^32) (Lb : L < 2^32) :
    ∃ t, Steps im s (loopCost w p k) (loopCost w p k) t ∧
      t.pc = (if dpSpan w p (k+1) + v = L then addr a 6 else addr a 0) ∧
      t.getReg .x11 = W (scratch (k+1)) ∧ t.getReg .x9 = W (d+8*dpSpan w p (k+1)) ∧
      t.getReg .x22 = W (dpSpan w p (k+1) + v) ∧ t.getReg .x23 = W (c - v) ∧
      t.getReg .x24 = W c ∧ t.getReg .x25 = W L ∧
      CellRow t w p (k+1) ∧ Pad t ∧ DataAt (segment w p (k+1)) d t ∧
      MemEqOutside [(scratch (k+1),scratch (k+1)+3552),(d,d+8*dpSpan w p (k+1))] s t := by
  obtain ⟨sp1,sp2⟩ := spanBounds w p (k+1)
  have wdl : wd ≤ 54 := by rw [← hwd]; unfold widthAt; split <;> omega
  -- addi x12,x11,e
  let b := (s.setReg .x12 (s.getReg .x11 + signExtend12 e)).setPC (addr a 1)
  have sb : Steps im s 1 1 b := by
    refine Steps.step ((CodeAt.fetch_at hc 0 c0 rfl s hp).trans d0) ?_ (Steps.refl _)
    unfold b
    rw [← addr_succ,← hp]
    rfl
  -- addi x10,x22,0
  let l := (b.setReg .x10 (b.getReg .x22 + signExtend12 f)).setPC (addr a 2)
  have bl : Steps im b 1 1 l := by
    refine Steps.step ((CodeAt.fetch_at hc 1 c1 rfl b rfl).trans d1) ?_ (Steps.refl _)
    unfold l
    rw [show addr a 2 = b.pc + 4#64 from (addr_succ a 1).symm]
    rfl
  -- jal x1,0x309c
  have lj := Steps.of_jal_ra ((CodeAt.fetch_at hc 2 c2 rfl l rfl).trans d2)
  let j := (l.setReg .x1 (l.pc + 4#64)).setPC (l.pc + signExtend21 g)
  have jp : j.pc = 0x309c := sg
  have j12 : j.getReg .x12 = W (scratch k - 8*widthAt w p k) := by
    change s.getReg .x11 + signExtend12 e = _
    rw [r,se,hwd,← BitVec.sub_eq_add_neg]
    exact bv_ofNat_sub (by unfold scratch;omega) (by unfold scratch;omega)
  have j10 : j.getReg .x10 = W (dpSpan w p (k+1)) := by
    change s.getReg .x22 + signExtend12 f = _
    rw [hn,sf,BitVec.add_zero]
  obtain ⟨m,jm,mp,m1,m9,m11,mr,mh,mm⟩ := evaluate_regs he jp r j12 h pad z hw lim hk
  have m10 : m.getReg .x10 = W (dpSpan w p (k+1)) := (mr .x10 (by decide)).trans j10
  obtain ⟨t,mt,tp,t11,t9,tr,td,tm⟩ :=
    emit_regs he mp m11 (m9.trans q) m10 mh hw hk ad dl dh
  have tp' : t.pc = a + 12#64 := by
    rw [tp,m1]
    exact back
  have sc : CodeAt im (a + 12#64) stepCode := CodeAt.sub hc 3 3 (by simp [stepCode])
  have run := symRun_reloc stepBlock step_indep sc t tp' trivial
  let x := stepBlock.res.st.toState t (stepBlock.res.pc.eval t + ((a + 12#64) - 0x1000#64))
  have t22 : t.getReg .x22 = W (dpSpan w p (k+1)) :=
    (tr .x22 (by decide)).trans ((mr .x22 (by decide)).trans hn)
  have t23 : t.getReg .x23 = W v := (tr .x23 (by decide)).trans ((mr .x23 (by decide)).trans h6)
  have t24 : t.getReg .x24 = W c := (tr .x24 (by decide)).trans ((mr .x24 (by decide)).trans h7)
  have t25 : t.getReg .x25 = W L := (tr .x25 (by decide)).trans ((mr .x25 (by decide)).trans h5)
  have sum : t.getReg .x22 + t.getReg .x23 = W (dpSpan w p (k+1) + v) := by
    rw [t22,t23,W,W,W,bv_ofNat_add]
  have x22 : x.getReg .x22 = W (dpSpan w p (k+1) + v) := by
    change t.getReg .x22 + t.getReg .x23 = _
    exact sum
  have x23 : x.getReg .x23 = W (c - v) := by
    change t.getReg .x24 - t.getReg .x23 = _
    rw [t24,t23]
    exact bv_ofNat_sub vc (by omega)
  have xp : x.pc = (if dpSpan w p (k+1) + v = L then addr a 6 else addr a 0) := by
    have hz : W (dpSpan w p (k+1) + v) = W L ↔ dpSpan w p (k+1) + v = L := bv_ne (by omega) (by omega)
    dsimp only [x,SymState.toState_pc]
    simp only [stepBlock.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,sum,t25,hz]
    split_ifs
    · show _ = a + 24#64
      exact bv_reloc_off a 12#64 0x100c#64 24#64 rfl
    · show _ = a + 0#64
      exact bv_reloc_off a 12#64 0xff4#64 0#64 rfl
  have xm : ∀ q, x.getMem q = t.getMem q := fun _ => rfl
  have n3 : stepBlock.res.steps = 3 := rfl
  have c3 : stepBlock.res.cycles = 3 := rfl
  rw [n3,c3] at run
  have all := ((((sb.trans bl).trans lj).trans jm).trans mt).trans run
  have lpad : Pad j := pad
  refine ⟨x,Steps.of_eq all (by unfold loopCost runCost;omega) (by unfold loopCost runCost;omega),
    xp,t11,t9,x22,x23,t24,t25,?_,?_,td,?_⟩
  · intro i hi
    rw [xm,read_away tm (by unfold scratch MEMORY_BYTES;omega) (.inl (by unfold scratch;omega))]
    exact mh i hi
  · intro j hj i hi hi'
    rw [xm,read_away tm (by unfold scratch MEMORY_BYTES;omega) (.inl (by unfold scratch;omega))]
    exact pad_write lpad mm j hj i hi hi'
  · intro v hv
    simp only [List.forall_mem_cons] at hv
    rw [xm]
    exact (tm v (by simpa using hv.2)).trans (mm v (by simpa using hv.1))

/-- The state after `n` rows from row `lo`, with output starting at `d`. -/
def RowGrp (w p lo n d : Nat) (s t : MachineState) : Prop :=
  t.getReg .x9 = W (d+(chunks w p lo n).length) ∧
  (∀ j, lo ≤ j → j ≤ lo+n → CellRow t w p j) ∧ Pad t ∧ DataAt (chunks w p lo n) d t ∧
  MemEqOutside [(scratch (lo+1),scratch (lo+n)+3552),(d,d+(chunks w p lo n).length)] s t

theorem chunks_append (w p lo m : Nat) : ∀ n,
    chunks w p lo (m+n) = chunks w p lo m ++ chunks w p (lo+m) n
  | 0 => by rw [Nat.add_zero,chunks,List.append_nil]
  | n+1 => by
    rw [← Nat.add_assoc,chunks,chunks_append w p lo m n,chunks,List.append_assoc,
      show lo+(m+n)+1 = lo+m+n+1 by omega]

/-- Byte length of a run of row segments. -/
theorem chunks_len_eq (w p lo n : Nat) :
    (chunks w p lo n).length = 8*dpStart w p (lo+n+1) - 8*dpStart w p (lo+1) := by
  have h := chunks_size w p lo n
  omega

theorem chunks_len8 (w p lo n : Nat) : (chunks w p lo n).length%8 = 0 := by
  have := chunks_size w p lo n
  omega

theorem scratch_mono {i j : Nat} (h : i ≤ j) : scratch i ≤ scratch j := by
  unfold scratch
  omega

/-- Two consecutive row groups make one. -/
theorem join_groups {w p lo m n d : Nat} {s u t : MachineState}
    (f : RowGrp w p lo m d s u) (g : RowGrp w p (lo+m) n (d+(chunks w p lo m).length) u t)
    (hk : lo+m+n ≤ 11) (dl : 0xff4a40 ≤ d)
    (du : d+(chunks w p lo (m+n)).length ≤ 0xffcf70) : RowGrp w p lo (m+n) d s t := by
  obtain ⟨u9,uc,_,ud,um⟩ := f
  obtain ⟨t9,tc,tz,td,tm⟩ := g
  have a1 : scratch (lo+1) ≤ scratch (lo+m+1) := scratch_mono (by omega)
  have a2 : scratch (lo+m)+3552 ≤ scratch (lo+(m+n))+3552 :=
    Nat.add_le_add_right (scratch_mono (by omega)) _
  have e := chunks_append w p lo m n
  have le := congrArg List.length e
  rw [List.length_append] at le
  refine ⟨?_,?_,tz,?_,?_⟩
  · rw [t9,le,Nat.add_assoc]
  · intro j lj hj
    by_cases c : lo+m ≤ j
    · exact tc j c (by omega)
    · intro i hi
      have x : (W (scratch j + 8*i)).toNat = scratch j + 8*i :=
        bv_ofNat_toNat_of_lt (by unfold scratch;omega)
      rw [tm _ (by simp only [List.forall_mem_cons,x]; exact
        ⟨.inl (by unfold scratch;omega),.inl (by unfold scratch;omega),by simp⟩)]
      exact uc j lj (by omega) i hi
  · rw [e]
    refine joinData ?_ td rfl (chunks_len8 w p lo m)
    rw [le] at du
    apply keep_data ud _ (by unfold MEMORY_BYTES;omega)
    intro x hx hx'
    exact tm x (by simp only [List.forall_mem_cons]; exact
      ⟨.inr (by unfold scratch;omega),.inl hx',by simp⟩)
  · intro x hx
    rw [le] at hx
    simp only [List.forall_mem_cons] at hx
    refine (tm x ?_).trans (um x ?_)
    · simp only [List.forall_mem_cons]
      refine ⟨?_,?_,by simp⟩
      · rcases hx.1 with h | h
        · exact .inl (lt_of_lt_of_le h a1)
        · exact .inr (by rw [show lo+m+n = lo+(m+n) by omega]; exact h)
      · rcases hx.2.1 with h | h
        · exact .inl (by omega)
        · exact .inr (by omega)
    · simp only [List.forall_mem_cons]
      refine ⟨?_,?_,by simp⟩
      · rcases hx.1 with h | h
        · exact .inl h
        · exact .inr (le_trans a2 h)
      · rcases hx.2.1 with h | h
        · exact .inl h
        · exact .inr (by omega)

/-- `rows` restated as a group. -/
theorem rows_grp (he : Engine im) (hc : CodeAt im a code) {w p lo d : Nat}
    (n : Nat) {s : MachineState} (calls : ∀ i < n, Call code a i w p (lo+i))
    (hp : s.pc = a) (r : s.getReg .x11 = W (scratch lo)) (q : s.getReg .x9 = W d)
    (h : CellRow s w p lo) (pad : Pad s)
    (zs : ∀ j < n, Zero s (lo+j+1) (4*quads w p (lo+j))) (hw : 1 < w) (lim : w ≤ 54)
    (hk : lo+n ≤ 11) (ad : d%8=0) (dl : 0xff4a40 ≤ d)
    (du : d+(chunks w p lo n).length ≤ 0xffcf70) :
    ∃ t, Steps im s (groupCost w p lo n) (groupCost w p lo n) t ∧
      t.pc = addr a (3*n) ∧ RowGrp w p lo n d s t := by
  obtain ⟨t,st,tp,_,t9,tc,tz,td,tm⟩ := rows he hc n calls hp r q h pad zs hw lim hk ad dl du
  exact ⟨t,st,tp,t9,tc,tz,td,tm⟩

section loop
variable {c0 c1 c2 : BitVec 32} {e f : BitVec 12} {g : BitVec 21} {wd : Nat}

/-- `n` loop rows that all branch back to the loop head. -/
theorem loop_cont (he : Engine im) (hc : CodeAt im a (c0 :: c1 :: c2 :: stepCode))
    (d0 : decodeInstruction c0 = some (.base (.ADDI .x12 .x11 e)))
    (d1 : decodeInstruction c1 = some (.base (.ADDI .x10 .x22 f)))
    (d2 : decodeInstruction c2 = some (.base (.JAL .x1 g)))
    (se : signExtend12 e = -W (8*wd)) (sf : signExtend12 f = 0#64)
    (sg : addr a 2 + signExtend21 g = 0x309c)
    (back : ((addr a 2 + 4#64) &&& ~~~1#64) = addr a 3)
    {w p lo d v c L : Nat} (n : Nat) {s : MachineState}
    (spans : ∀ i < n, widthAt w p (lo+i) = wd ∧
      dpSpan w p (lo+i+1) + tog v c i = dpSpan w p (lo+i+2) ∧ dpSpan w p (lo+i+2) ≠ L)
    (hp : s.pc = addr a 0) (r : s.getReg .x11 = W (scratch lo)) (q : s.getReg .x9 = W d)
    (hn : s.getReg .x22 = W (dpSpan w p (lo+1))) (h6 : s.getReg .x23 = W v)
    (h7 : s.getReg .x24 = W c) (h5 : s.getReg .x25 = W L)
    (h : CellRow s w p lo) (pad : Pad s)
    (zs : ∀ j < n, Zero s (lo+j+1) (4*quads w p (lo+j))) (hw : 1 < w) (lim : w ≤ 54)
    (hk : lo+n < 11) (ad : d%8=0) (dl : 0xff4a40 ≤ d)
    (dh : d+(chunks w p lo n).length ≤ 0xffcf70) (vc : v ≤ c) (cb : c ≤ 2^32) (Lb : L < 2^32) :
    ∃ t, Steps im s (groupCost w p lo n + 3*n) (groupCost w p lo n + 3*n) t ∧
      t.pc = addr a 0 ∧ t.getReg .x11 = W (scratch (lo+n)) ∧
      t.getReg .x22 = W (dpSpan w p (lo+n+1)) ∧ t.getReg .x23 = W (tog v c n) ∧
      t.getReg .x24 = W c ∧ t.getReg .x25 = W L ∧ RowGrp w p lo n d s t := by
  induction n with
  | zero =>
    refine ⟨s,Steps.refl _,hp,r,hn,h6,h7,h5,q,?_,pad,?_,fun _ _ => rfl⟩
    · intro j hj hj'
      rwa [show j = lo by omega]
    · intro i hi; change 8*i < 0 at hi; omega
  | succ n ih =>
    rw [chunks,List.length_append,segment_length hw] at dh
    obtain ⟨sp1,sp2,sp3⟩ := spans n (by omega)
    obtain ⟨u',su,up,ur,un,u6,u7,u5,uq,uh,uz,ut,um⟩ :=
      ih (fun i hi => spans i (by omega)) (fun j hj => zs j (by omega)) (by omega) (by omega)
    obtain ⟨t,step,tp,tr,tq,t10,t6,t7,t5,th,tz,td,tm⟩ :=
      loop_row he hc d0 d1 d2 se sf sg back (k:=lo+n) up ur uq un u6 u7 u5 sp1
        (uh _ (by omega) le_rfl) uz (zero_keep (zs n (by omega)) um (by omega) (by omega) dl) hw lim (by omega) (by have := chunks_len8 w p lo n; omega)
        (by omega) (by omega) (tog_le vc n) cb Lb
    rw [if_neg (by rw [sp2]; exact sp3)] at tp
    have j : RowGrp w p (lo+n) 1 (d+(chunks w p lo n).length) u' t := by
      refine ⟨?_,?_,tz,?_,?_⟩
      · rw [tq,chunks,chunks,List.nil_append,segment_length hw,Nat.add_zero]
      · intro j' hj hj'
        by_cases e : j' = lo+n+1
        · rw [e]; exact th
        · rw [show j' = lo+n by omega]
          intro i hi
          have x : (W (scratch (lo+n) + 8*i)).toNat = scratch (lo+n) + 8*i :=
            bv_ofNat_toNat_of_lt (by unfold scratch;omega)
          rw [tm _ (by simp only [List.forall_mem_cons,x]; exact
            ⟨.inl (by unfold scratch;omega),.inl (by unfold scratch;omega),by simp⟩)]
          exact uh _ (by omega) le_rfl i hi
      · rw [chunks,chunks,List.nil_append,Nat.add_zero]
        exact td
      · rw [chunks,chunks,List.nil_append,segment_length hw,Nat.add_zero]
        exact tm
    have all := join_groups ⟨uq,uh,uz,ut,um⟩ j (by omega) dl
      (by rw [chunks,List.length_append,segment_length hw]; omega)
    have gc : groupCost w p lo (n+1) = groupCost w p lo n + runCost w p (lo+n) := rfl
    refine ⟨t,Steps.of_eq (su.trans step) (by rw [gc]; unfold loopCost; omega)
      (by rw [gc]; unfold loopCost; omega),tp,tr,?_,?_,t7,t5,all⟩
    · rw [t10,sp2,show lo+(n+1)+1 = lo+n+2 by omega]
    · rw [t6,tog_succ vc]

/-- `n` looped rows that branch back, then one that falls through. -/
theorem loop_all (he : Engine im) (hc : CodeAt im a (c0 :: c1 :: c2 :: stepCode))
    (d0 : decodeInstruction c0 = some (.base (.ADDI .x12 .x11 e)))
    (d1 : decodeInstruction c1 = some (.base (.ADDI .x10 .x22 f)))
    (d2 : decodeInstruction c2 = some (.base (.JAL .x1 g)))
    (se : signExtend12 e = -W (8*wd)) (sf : signExtend12 f = 0#64)
    (sg : addr a 2 + signExtend21 g = 0x309c)
    (back : ((addr a 2 + 4#64) &&& ~~~1#64) = addr a 3)
    {w p lo d v c L : Nat} (n : Nat) {s : MachineState}
    (spans : ∀ i < n, widthAt w p (lo+i) = wd ∧
      dpSpan w p (lo+i+1) + tog v c i = dpSpan w p (lo+i+2) ∧ dpSpan w p (lo+i+2) ≠ L)
    (last : widthAt w p (lo+n) = wd ∧ dpSpan w p (lo+n+1) + tog v c n = L)
    (hp : s.pc = addr a 0) (r : s.getReg .x11 = W (scratch lo)) (q : s.getReg .x9 = W d)
    (hn : s.getReg .x22 = W (dpSpan w p (lo+1))) (h6 : s.getReg .x23 = W v)
    (h7 : s.getReg .x24 = W c) (h5 : s.getReg .x25 = W L)
    (h : CellRow s w p lo) (pad : Pad s)
    (zs : ∀ j < n+1, Zero s (lo+j+1) (4*quads w p (lo+j))) (hw : 1 < w) (lim : w ≤ 54)
    (hk : lo+n < 11) (ad : d%8=0) (dl : 0xff4a40 ≤ d)
    (dh : d+(chunks w p lo (n+1)).length ≤ 0xffcf70) (vc : v ≤ c) (cb : c ≤ 2^32) (Lb : L < 2^32) :
    ∃ t, Steps im s (groupCost w p lo (n+1) + 3*(n+1)) (groupCost w p lo (n+1) + 3*(n+1)) t ∧
      t.pc = addr a 6 ∧ t.getReg .x11 = W (scratch (lo+(n+1))) ∧ RowGrp w p lo (n+1) d s t := by
  rw [chunks,List.length_append,segment_length hw] at dh
  obtain ⟨sp1,sp2⟩ := last
  obtain ⟨u',su,up,ur,un,u6,u7,u5,uq,uh,uz,ut,um⟩ :=
    loop_cont he hc d0 d1 d2 se sf sg back n spans hp r q hn h6 h7 h5 h pad
      (fun j hj => zs j (by omega)) hw lim hk ad dl
      (by omega) vc cb Lb
  obtain ⟨t,step,tp,tr,tq,t10,t6,t7,t5,th,tz,td,tm⟩ :=
    loop_row he hc d0 d1 d2 se sf sg back (k:=lo+n) up ur uq un u6 u7 u5 sp1
      (uh _ (by omega) le_rfl) uz (zero_keep (zs n (by omega)) um (by omega) (by omega) dl) hw lim (by omega) (by have := chunks_len8 w p lo n; omega)
      (by omega) (by omega) (tog_le vc n) cb Lb
  rw [if_pos sp2] at tp
  have j : RowGrp w p (lo+n) 1 (d+(chunks w p lo n).length) u' t := by
    refine ⟨?_,?_,tz,?_,?_⟩
    · rw [tq,chunks,chunks,List.nil_append,segment_length hw,Nat.add_zero]
    · intro j' hj hj'
      by_cases e : j' = lo+n+1
      · rw [e]; exact th
      · rw [show j' = lo+n by omega]
        intro i hi
        have x : (W (scratch (lo+n) + 8*i)).toNat = scratch (lo+n) + 8*i :=
          bv_ofNat_toNat_of_lt (by unfold scratch;omega)
        rw [tm _ (by simp only [List.forall_mem_cons,x]; exact
          ⟨.inl (by unfold scratch;omega),.inl (by unfold scratch;omega),by simp⟩)]
        exact uh _ (by omega) le_rfl i hi
    · rw [chunks,chunks,List.nil_append,Nat.add_zero]
      exact td
    · rw [chunks,chunks,List.nil_append,segment_length hw,Nat.add_zero]
      exact tm
  have all := join_groups ⟨uq,uh,uz,ut,um⟩ j (by omega) dl
    (by rw [chunks,List.length_append,segment_length hw]; omega)
  have gc : groupCost w p lo (n+1) = groupCost w p lo n + runCost w p (lo+n) := rfl
  refine ⟨t,Steps.of_eq (su.trans step) (by rw [gc]; unfold loopCost; omega)
    (by rw [gc]; unfold loopCost; omega),tp,?_,all⟩
  rw [tr,show lo+(n+1) = lo+n+1 by omega]

end loop

/-! ## Link P4: constant-step row loop

`loop: addi x12,x11,E ; addi x10,x22,0 ; jal x1,0x309c ; addi x22,x22,21 ; bne x22,x25,loop`.
The row routine clobbers x5..x10, so x22 holds the retained word count of the next row (it grows
by 21 per row) and x25 the count after the last looped row. -/

def stepKCode : List (BitVec 32) := [0x015b0b13#32, 0xff9b18e3#32]
shrincs_block stepKBlock := symRun {} stepKCode 0x1000#64 3

theorem stepK_indep : allPcIndep stepKCode = true := by decide

def loopKCost (w p k : Nat) := runCost w p k + 2

theorem loopK_row (he : Engine im) {c0 c1 c2 : BitVec 32} {e f : BitVec 12} {g : BitVec 21} {wd : Nat}
    (hc : CodeAt im a (c0 :: c1 :: c2 :: stepKCode))
    (d0 : decodeInstruction c0 = some (.base (.ADDI .x12 .x11 e)))
    (d1 : decodeInstruction c1 = some (.base (.ADDI .x10 .x22 f)))
    (d2 : decodeInstruction c2 = some (.base (.JAL .x1 g)))
    (se : signExtend12 e = -W (8*wd)) (sf : signExtend12 f = 0#64)
    (sg : addr a 2 + signExtend21 g = 0x309c)
    (back : ((addr a 2 + 4#64) &&& ~~~1#64) = addr a 3)
    {s : MachineState} {w p k d L : Nat}
    (hp : s.pc = addr a 0) (r : s.getReg .x11 = W (scratch k)) (q : s.getReg .x9 = W d)
    (hn : s.getReg .x22 = W (dpSpan w p (k+1))) (h5 : s.getReg .x25 = W L)
    (hwd : widthAt w p k = wd)
    (h : CellRow s w p k) (pad : Pad s) (z : Zero s (k+1) (4*quads w p k))
    (hw : 1 < w) (lim : w ≤ 54) (hk : k < 11)
    (ad : d%8=0) (dl : 0xff4a40 ≤ d) (dh : d+8*dpSpan w p (k+1) ≤ 0xffcf70) (Lb : L < 2^32) :
    ∃ t, Steps im s (loopKCost w p k) (loopKCost w p k) t ∧
      t.pc = (if dpSpan w p (k+1) + 21 = L then addr a 5 else addr a 0) ∧
      t.getReg .x11 = W (scratch (k+1)) ∧ t.getReg .x9 = W (d+8*dpSpan w p (k+1)) ∧
      t.getReg .x22 = W (dpSpan w p (k+1) + 21) ∧ t.getReg .x25 = W L ∧
      CellRow t w p (k+1) ∧ Pad t ∧ DataAt (segment w p (k+1)) d t ∧
      MemEqOutside [(scratch (k+1),scratch (k+1)+3552),(d,d+8*dpSpan w p (k+1))] s t := by
  obtain ⟨sp1,sp2⟩ := spanBounds w p (k+1)
  have wdl : wd ≤ 54 := by rw [← hwd]; unfold widthAt; split <;> omega
  -- addi x12,x11,e
  let b := (s.setReg .x12 (s.getReg .x11 + signExtend12 e)).setPC (addr a 1)
  have sb : Steps im s 1 1 b := by
    refine Steps.step ((CodeAt.fetch_at hc 0 c0 rfl s hp).trans d0) ?_ (Steps.refl _)
    unfold b
    rw [← addr_succ,← hp]
    rfl
  -- addi x10,x22,0
  let l := (b.setReg .x10 (b.getReg .x22 + signExtend12 f)).setPC (addr a 2)
  have bl : Steps im b 1 1 l := by
    refine Steps.step ((CodeAt.fetch_at hc 1 c1 rfl b rfl).trans d1) ?_ (Steps.refl _)
    unfold l
    rw [show addr a 2 = b.pc + 4#64 from (addr_succ a 1).symm]
    rfl
  -- jal x1,0x309c
  have lj := Steps.of_jal_ra ((CodeAt.fetch_at hc 2 c2 rfl l rfl).trans d2)
  let j := (l.setReg .x1 (l.pc + 4#64)).setPC (l.pc + signExtend21 g)
  have jp : j.pc = 0x309c := sg
  have j12 : j.getReg .x12 = W (scratch k - 8*widthAt w p k) := by
    change s.getReg .x11 + signExtend12 e = _
    rw [r,se,hwd,← BitVec.sub_eq_add_neg]
    exact bv_ofNat_sub (by unfold scratch;omega) (by unfold scratch;omega)
  have j10 : j.getReg .x10 = W (dpSpan w p (k+1)) := by
    change s.getReg .x22 + signExtend12 f = _
    rw [hn,sf,BitVec.add_zero]
  obtain ⟨m,jm,mp,m1,m9,m11,mr,mh,mm⟩ := evaluate_regs he jp r j12 h pad z hw lim hk
  have m10 : m.getReg .x10 = W (dpSpan w p (k+1)) := (mr .x10 (by decide)).trans j10
  obtain ⟨t,mt,tp,t11,t9,tr,td,tm⟩ :=
    emit_regs he mp m11 (m9.trans q) m10 mh hw hk ad dl dh
  have tp' : t.pc = a + 12#64 := by
    rw [tp,m1]
    exact back
  have sc : CodeAt im (a + 12#64) stepKCode := CodeAt.sub hc 3 2 (by simp [stepKCode])
  have run := symRun_reloc stepKBlock stepK_indep sc t tp' trivial
  let x := stepKBlock.res.st.toState t (stepKBlock.res.pc.eval t + ((a + 12#64) - 0x1000#64))
  have t22 : t.getReg .x22 = W (dpSpan w p (k+1)) :=
    (tr .x22 (by decide)).trans ((mr .x22 (by decide)).trans hn)
  have t5 : t.getReg .x25 = W L := (tr .x25 (by decide)).trans ((mr .x25 (by decide)).trans h5)
  have sum : t.getReg .x22 + 21#64 = W (dpSpan w p (k+1) + 21) := by
    rw [t22,show (21#64 : BitVec 64) = W 21 from rfl,W,W,bv_ofNat_add]
  have x10 : x.getReg .x22 = W (dpSpan w p (k+1) + 21) := by
    change t.getReg .x22 + 21#64 = _
    exact sum
  have xp : x.pc = (if dpSpan w p (k+1) + 21 = L then addr a 5 else addr a 0) := by
    have hz : W (dpSpan w p (k+1) + 21) = W L ↔ dpSpan w p (k+1) + 21 = L :=
      bv_ne (by omega) (by omega)
    dsimp only [x,SymState.toState_pc]
    simp only [stepKBlock.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,sum,t5,hz]
    split_ifs
    · show _ = a + 20#64
      exact bv_reloc_off a 12#64 0x1008#64 20#64 rfl
    · show _ = a + 0#64
      exact bv_reloc_off a 12#64 0xff4#64 0#64 rfl
  have xm : ∀ q, x.getMem q = t.getMem q := fun _ => rfl
  have n2 : stepKBlock.res.steps = 2 := rfl
  have c2 : stepKBlock.res.cycles = 2 := rfl
  rw [n2,c2] at run
  have all := ((((sb.trans bl).trans lj).trans jm).trans mt).trans run
  have lpad : Pad j := pad
  refine ⟨x,Steps.of_eq all (by unfold loopKCost runCost;omega) (by unfold loopKCost runCost;omega),
    xp,t11,t9,x10,t5,?_,?_,td,?_⟩
  · intro i hi
    rw [xm,read_away tm (by unfold scratch MEMORY_BYTES;omega) (.inl (by unfold scratch;omega))]
    exact mh i hi
  · intro j hj i hi hi'
    rw [xm,read_away tm (by unfold scratch MEMORY_BYTES;omega) (.inl (by unfold scratch;omega))]
    exact pad_write lpad mm j hj i hi hi'
  · intro v hv
    simp only [List.forall_mem_cons] at hv
    rw [xm]
    exact (tm v (by simpa using hv.2)).trans (mm v (by simpa using hv.1))

section loopK
variable {c0 c1 c2 : BitVec 32} {e f : BitVec 12} {g : BitVec 21} {wd : Nat}

/-- `n` constant-step loop rows that all branch back to the loop head. -/
theorem loopK_cont (he : Engine im) (hc : CodeAt im a (c0 :: c1 :: c2 :: stepKCode))
    (d0 : decodeInstruction c0 = some (.base (.ADDI .x12 .x11 e)))
    (d1 : decodeInstruction c1 = some (.base (.ADDI .x10 .x22 f)))
    (d2 : decodeInstruction c2 = some (.base (.JAL .x1 g)))
    (se : signExtend12 e = -W (8*wd)) (sf : signExtend12 f = 0#64)
    (sg : addr a 2 + signExtend21 g = 0x309c)
    (back : ((addr a 2 + 4#64) &&& ~~~1#64) = addr a 3)
    {w p lo d L : Nat} (n : Nat) {s : MachineState}
    (spans : ∀ i < n, widthAt w p (lo+i) = wd ∧
      dpSpan w p (lo+i+1) + 21 = dpSpan w p (lo+i+2) ∧ dpSpan w p (lo+i+2) ≠ L)
    (hp : s.pc = addr a 0) (r : s.getReg .x11 = W (scratch lo)) (q : s.getReg .x9 = W d)
    (hn : s.getReg .x22 = W (dpSpan w p (lo+1))) (h5 : s.getReg .x25 = W L)
    (h : CellRow s w p lo) (pad : Pad s)
    (zs : ∀ j < n, Zero s (lo+j+1) (4*quads w p (lo+j))) (hw : 1 < w) (lim : w ≤ 54)
    (hk : lo+n < 11) (ad : d%8=0) (dl : 0xff4a40 ≤ d)
    (dh : d+(chunks w p lo n).length ≤ 0xffcf70) (Lb : L < 2^32) :
    ∃ t, Steps im s (groupCost w p lo n + 2*n) (groupCost w p lo n + 2*n) t ∧
      t.pc = addr a 0 ∧ t.getReg .x11 = W (scratch (lo+n)) ∧
      t.getReg .x22 = W (dpSpan w p (lo+n+1)) ∧ t.getReg .x25 = W L ∧ RowGrp w p lo n d s t := by
  induction n with
  | zero =>
    refine ⟨s,Steps.refl _,hp,r,hn,h5,q,?_,pad,?_,fun _ _ => rfl⟩
    · intro j hj hj'
      rwa [show j = lo by omega]
    · intro i hi; change 8*i < 0 at hi; omega
  | succ n ih =>
    rw [chunks,List.length_append,segment_length hw] at dh
    obtain ⟨sp1,sp2,sp3⟩ := spans n (by omega)
    obtain ⟨u',su,up,ur,un,u5,uq,uh,uz,ut,um⟩ :=
      ih (fun i hi => spans i (by omega)) (fun j hj => zs j (by omega)) (by omega) (by omega)
    obtain ⟨t,step,tp,tr,tq,t10,t5,th,tz,td,tm⟩ :=
      loopK_row he hc d0 d1 d2 se sf sg back (k:=lo+n) up ur uq un u5 sp1 (uh _ (by omega) le_rfl)
        uz (zero_keep (zs n (by omega)) um (by omega) (by omega) dl) hw lim (by omega) (by have := chunks_len8 w p lo n; omega) (by omega) (by omega) Lb
    rw [if_neg (by rw [sp2]; exact sp3)] at tp
    have j : RowGrp w p (lo+n) 1 (d+(chunks w p lo n).length) u' t := by
      refine ⟨?_,?_,tz,?_,?_⟩
      · rw [tq,chunks,chunks,List.nil_append,segment_length hw,Nat.add_zero]
      · intro j' hj hj'
        by_cases e : j' = lo+n+1
        · rw [e]; exact th
        · rw [show j' = lo+n by omega]
          intro i hi
          have x : (W (scratch (lo+n) + 8*i)).toNat = scratch (lo+n) + 8*i :=
            bv_ofNat_toNat_of_lt (by unfold scratch;omega)
          rw [tm _ (by simp only [List.forall_mem_cons,x]; exact
            ⟨.inl (by unfold scratch;omega),.inl (by unfold scratch;omega),by simp⟩)]
          exact uh _ (by omega) le_rfl i hi
      · rw [chunks,chunks,List.nil_append,Nat.add_zero]
        exact td
      · rw [chunks,chunks,List.nil_append,segment_length hw,Nat.add_zero]
        exact tm
    have all := join_groups ⟨uq,uh,uz,ut,um⟩ j (by omega) dl
      (by rw [chunks,List.length_append,segment_length hw]; omega)
    have gc : groupCost w p lo (n+1) = groupCost w p lo n + runCost w p (lo+n) := rfl
    refine ⟨t,Steps.of_eq (su.trans step) (by rw [gc]; unfold loopKCost; omega)
      (by rw [gc]; unfold loopKCost; omega),tp,tr,?_,t5,all⟩
    rw [t10,sp2,show lo+(n+1)+1 = lo+n+2 by omega]

/-- `n` constant-step loop rows that branch back, then one that falls through. -/
theorem loopK_all (he : Engine im) (hc : CodeAt im a (c0 :: c1 :: c2 :: stepKCode))
    (d0 : decodeInstruction c0 = some (.base (.ADDI .x12 .x11 e)))
    (d1 : decodeInstruction c1 = some (.base (.ADDI .x10 .x22 f)))
    (d2 : decodeInstruction c2 = some (.base (.JAL .x1 g)))
    (se : signExtend12 e = -W (8*wd)) (sf : signExtend12 f = 0#64)
    (sg : addr a 2 + signExtend21 g = 0x309c)
    (back : ((addr a 2 + 4#64) &&& ~~~1#64) = addr a 3)
    {w p lo d L : Nat} (n : Nat) {s : MachineState}
    (spans : ∀ i < n, widthAt w p (lo+i) = wd ∧
      dpSpan w p (lo+i+1) + 21 = dpSpan w p (lo+i+2) ∧ dpSpan w p (lo+i+2) ≠ L)
    (last : widthAt w p (lo+n) = wd ∧ dpSpan w p (lo+n+1) + 21 = L)
    (hp : s.pc = addr a 0) (r : s.getReg .x11 = W (scratch lo)) (q : s.getReg .x9 = W d)
    (hn : s.getReg .x22 = W (dpSpan w p (lo+1))) (h5 : s.getReg .x25 = W L)
    (h : CellRow s w p lo) (pad : Pad s)
    (zs : ∀ j < n+1, Zero s (lo+j+1) (4*quads w p (lo+j))) (hw : 1 < w) (lim : w ≤ 54)
    (hk : lo+n < 11) (ad : d%8=0) (dl : 0xff4a40 ≤ d)
    (dh : d+(chunks w p lo (n+1)).length ≤ 0xffcf70) (Lb : L < 2^32) :
    ∃ t, Steps im s (groupCost w p lo (n+1) + 2*(n+1)) (groupCost w p lo (n+1) + 2*(n+1)) t ∧
      t.pc = addr a 5 ∧ t.getReg .x11 = W (scratch (lo+(n+1))) ∧ RowGrp w p lo (n+1) d s t := by
  rw [chunks,List.length_append,segment_length hw] at dh
  obtain ⟨sp1,sp2⟩ := last
  obtain ⟨u',su,up,ur,un,u5,uq,uh,uz,ut,um⟩ :=
    loopK_cont he hc d0 d1 d2 se sf sg back n spans hp r q hn h5 h pad
      (fun j hj => zs j (by omega)) hw lim hk ad dl (by omega) Lb
  obtain ⟨t,step,tp,tr,tq,t10,t5,th,tz,td,tm⟩ :=
    loopK_row he hc d0 d1 d2 se sf sg back (k:=lo+n) up ur uq un u5 sp1 (uh _ (by omega) le_rfl)
      uz (zero_keep (zs n (by omega)) um (by omega) (by omega) dl) hw lim (by omega) (by have := chunks_len8 w p lo n; omega) (by omega) (by omega) Lb
  rw [if_pos sp2] at tp
  have j : RowGrp w p (lo+n) 1 (d+(chunks w p lo n).length) u' t := by
    refine ⟨?_,?_,tz,?_,?_⟩
    · rw [tq,chunks,chunks,List.nil_append,segment_length hw,Nat.add_zero]
    · intro j' hj hj'
      by_cases e : j' = lo+n+1
      · rw [e]; exact th
      · rw [show j' = lo+n by omega]
        intro i hi
        have x : (W (scratch (lo+n) + 8*i)).toNat = scratch (lo+n) + 8*i :=
          bv_ofNat_toNat_of_lt (by unfold scratch;omega)
        rw [tm _ (by simp only [List.forall_mem_cons,x]; exact
          ⟨.inl (by unfold scratch;omega),.inl (by unfold scratch;omega),by simp⟩)]
        exact uh _ (by omega) le_rfl i hi
    · rw [chunks,chunks,List.nil_append,Nat.add_zero]
      exact td
    · rw [chunks,chunks,List.nil_append,segment_length hw,Nat.add_zero]
      exact tm
  have all := join_groups ⟨uq,uh,uz,ut,um⟩ j (by omega) dl
    (by rw [chunks,List.length_append,segment_length hw]; omega)
  have gc : groupCost w p lo (n+1) = groupCost w p lo n + runCost w p (lo+n) := rfl
  refine ⟨t,Steps.of_eq (su.trans step) (by rw [gc]; unfold loopKCost; omega)
    (by rw [gc]; unfold loopKCost; omega),tp,?_,all⟩
  rw [tr,show lo+(n+1) = lo+n+1 by omega]

end loopK

end ShrincsGolfCandidate.S2769.Machine.Vdp
