-- Modified 2026-12-17 (Yukon, link U3): sign boot row/emit routine (15 words) moved into never-executed sign padding at 0x2414; base Yukon link U2 on Sikloon-btc PR 1002 (725df6cd), itself from PR 1000, PiHiker PR 993, PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, link U1 = our T3): signer row-call block as counted loops; orphan LzTape.lean removed; base Sikloon-btc PR 1002 (725df6cd), itself from PR 1000, PiHiker PR 993, PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, quad routine for the digits 7..10): the signer packer is 12 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, quad routine shared with the chain loop): the signer packer is 22 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, packed path quads): the signer packer is 84 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, helper moves on PR 993): muladd and emit_var leave the packer for the never-executed padding at 0x651c and 0x1e94, as in PR 989; the packer is 25 words shorter.
-- Modified 2026-12-17 (Yukon, hole fill on PR 993): carry, reread and fOpen move into never-executed padding (0x61d4, 0x6694, 0x1c48) as in the hole-fill layout of PR 989; the signer tail is 96 words shorter.
-- Modified 2026-12-17 (Yukon, chunk join): the signer header is 80 words shorter; the packer address, lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, shared route tails): the signer packer is 96 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- PiHiker, 2026-12-16. Share the signer conversion loop and fit two startup routines in the released slots.
-- PiHiker, 2026-12-16. Pack the route operands into a single LUI and share the decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
import ShrincsGolfCandidate.Match.Machine.DpRoutines

/-! # One row of the initialization program -/

namespace ShrincsGolfCandidate.S2769.Machine.DpBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000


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
    addr a (3*i+2) + signExtend21 g = 0x2414 ∧
    ((addr a (3*i+2) + 4#64) &&& ~~~1#64) = addr a (3*(i+1))

theorem addr_succ (a : Word) (i : Nat) : addr a i + 4#64 = addr a (i+1) := by
  rw [addr,addr,BitVec.add_assoc,Nat.mul_succ,W,W,BitVec.ofNat_add]

theorem launch {s : MachineState} {i w p k : Nat} (hc : CodeAt im a code)
    (c : Call code a i w p k) (hp : s.pc = addr a (3*i))
    (r : s.getReg .x11 = W (scratch k)) (hw : w ≤ 54) (hk : k < 11) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = 0x2414 ∧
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

def runCost (w p k : Nat) := 4460+10*dpSpan w p (k+1)

theorem one_row (he : Engine im) {s : MachineState} {i w p k d : Nat}
    (hc : CodeAt im a code) (c : Call code a i w p k) (hp : s.pc = addr a (3*i))
    (r : s.getReg .x11 = W (scratch k)) (q : s.getReg .x9 = W d)
    (h : CellRow s w p k) (pad : Pad s) (hw : 1 < w) (lim : w ≤ 54) (hk : k < 11)
    (ad : d%8=0) (dl : 0xff4a40 ≤ d) (du : d+8*dpSpan w p (k+1) ≤ 0xffcf70) :
    ∃ t, Steps im s (runCost w p k) (runCost w p k) t ∧
      t.pc = addr a (3*(i+1)) ∧ t.getReg .x11 = W (scratch (k+1)) ∧
      t.getReg .x9 = W (d+8*dpSpan w p (k+1)) ∧
      CellRow t w p (k+1) ∧ Pad t ∧ DataAt (segment w p (k+1)) d t ∧
      MemEqOutside [(scratch (k+1),scratch (k+1)+3552),(d,d+8*dpSpan w p (k+1))] s t := by
  obtain ⟨b,sb,bp,ret,b9,b10,b11,b12,bm⟩ := launch hc c hp r lim hk
  have bv : CellRow b w p k := fun i hi => (bm _).trans (h i hi)
  have bp' : Pad b := fun k hk i hi hj => (bm _).trans (pad k hk i hi hj)
  obtain ⟨u,bu,up,u1,u9,u10,u11,ur,um⟩ := evaluate he bp b11 b12 bv bp' hw lim hk
  obtain ⟨t,ut,tp,t11,t9,td,tm⟩ :=
    emit he up u11 (u9.trans (b9.trans q)) (u10.trans b10) ur hw hk ad dl du
  rw [u1,ret] at tp
  unfold runCost
  rw [show 4460+10*dpSpan w p (k+1)=3+4448+(9+10*dpSpan w p (k+1)) by omega]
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
    unfold segment last
    rw [widths_succ,dpRows,List.getLastD_concat]

theorem chunks_size (w p lo n : Nat) :
    8*dpStart w p (lo+n+1) = 8*dpStart w p (lo+1) + (chunks w p lo n).length := by
  have h := congrArg List.length (chunks_pack w p lo n)
  rw [List.length_append,dpPack_length,dpPack_length,widths_length,widths_length] at h
  exact h

def fixedTail : List Byte := (dataSections.drop 6).flatMap Prod.snd

theorem split_data {s : MachineState} {x y : List Byte} {a b : Nat} (h : DataAt (x ++ y) a s)
    (hb : a + x.length = b) (al : x.length%8 = 0) : DataAt x a s ∧ DataAt y b s := by
  constructor
  · intro i hi
    have z := h i (by rw [List.length_append]; omega)
    rw [Machine.drop_take_left (by omega)] at z
    exact z
  · intro i hi
    have z := h (x.length/8+i) (by rw [List.length_append];omega)
    rw [show a+8*(x.length/8+i) = b+8*i by omega,
        show 8*(x.length/8+i) = x.length+8*i by omega,
        List.drop_append, List.drop_eq_nil_of_le (by omega),List.nil_append,
        Nat.add_sub_cancel_left] at z
    exact z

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
    (h : CellRow s w p lo) (pad : Pad s) (hw : 1 < w) (lim : w ≤ 54)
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
      ih (fun i hi => calls i (by omega)) (by omega) (by omega)
    obtain ⟨t,step,tp,tr,tq,th,tz,td,tm⟩ :=
      one_row he hc (calls n (by omega)) up ur uq (uh _ (by omega) le_rfl) uz hw lim (by omega)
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


/-! ## Link T3 (our S1/P2): register frames and the counted row loop -/

/-- Registers the row routine at 0x2414 may change before it reaches 0x2430. -/
def rowUsed : List Reg := [.x3,.x8,.x11,.x12,.x13,.x14,.x15,.x16,.x17]
/-- Registers the emit routine at 0x2430 may change. -/
def emitUsed : List Reg := [.x3,.x8,.x9,.x12,.x13,.x14,.x15,.x16,.x17]

/-- `evaluate` with the full register frame. -/
theorem evaluate_regs (hc : Engine im) {s : MachineState} {w p k : Nat}
    (hp : s.pc = 0x2414) (ha : s.getReg .x11 = W (scratch k))
    (hb : s.getReg .x12 = W (scratch k - 8*widthAt w p k))
    (h : CellRow s w p k) (pad : Pad s) (hw : 1 < w) (lim : w ≤ 54) (hk : k < 11) :
    ∃ t, Steps im s 4448 4448 t ∧ t.pc = 0x2430 ∧ t.getReg .x1 = s.getReg .x1 ∧
      t.getReg .x9 = s.getReg .x9 ∧ t.getReg .x11 = W (scratch (k+1)) ∧
      RegsPreserved rowUsed s t ∧
      CellRow t w p (k+1) ∧ MemEqOutside [(scratch (k+1),scratch (k+1)+3552)] s t := by
  have st := symRun_sound setRowBlock hc.row s hp trivial
  let u := setRowBlock.res.toState s
  have e : s.getReg .x11 + 4096#64 = W (scratch (k+1)) := by rw [ha,next_scratch]
  have ur : ScanRegs u (scratch k) (scratch k - 8*widthAt w p k) (scratch (k+1)) 444 0 :=
    ⟨ha,hb,e,rfl,rfl⟩
  have upr : RegsPreserved rowUsed s u := SymState.regsPreserved rfl s _
  have u3 : u.getReg .x3 = 0x2430 := rfl
  have hu : CellRow u w p k := fun i hi => h i hi
  have pu : Pad u := fun k hk j h1 h2 => pad k hk j h1 h2
  obtain ⟨v,uv,vp,vr,vw,vm⟩ := build_row hc.scan (rfl : u.pc = 0x7810) ur hu pu hw lim hk
  have ret := symRun_sound exitScanBlock hc.exit v vp trivial
  have rpr : RegsPreserved rowUsed v (exitScanBlock.res.toState v) :=
    SymState.regsPreserved rfl v _
  have all : RegsPreserved rowUsed s (exitScanBlock.res.toState v) :=
    (upr.trans (vr.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans rpr
      (fun _ h => h) (fun _ h => h)
  refine ⟨_,(st.trans uv).trans ret,?_,all .x1 (by decide),all .x9 (by decide),
    (vr .x11 (by decide)).trans e,all,fun i hi => vw i hi,fun q hq => vm q hq⟩
  change v.getReg .x3 &&& ~~~1#64 = _
  rw [vr .x3 (by decide),u3]
  rfl

/-- `transfer` with the full register frame. -/
theorem transfer_regs (hc : Engine im) {s : MachineState} {a d n : Nat}
    (hp : s.pc = 0x2434) (ha : s.getReg .x8 = W a) (hd : s.getReg .x9 = W d)
    (hn : s.getReg .x10 = W n) (pos : 0 < n) (lo : 8 ≤ a)
    (aa : a%8=0) (ad : d%8=0)
    (na : a+8*n ≤ MEMORY_BYTES) (nd : d+8*n ≤ MEMORY_BYTES)
    (sep : a+8*n ≤ d ∨ d+8*n+8 ≤ a) :
    ∃ t, Steps im s (5+10*n+1+2) (5+10*n+1+2) t ∧
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ t.getReg .x11 = s.getReg .x11 ∧
      t.getReg .x9 = W (d+8*n) ∧ RegsPreserved emitUsed s t ∧
      (∀ i < n, t.getMem (W (d+8*i)) = s.getMem (W (a+8*i))) ∧
      MemEqOutside [(d,d+8*n)] s t := by
  have e := negEight lo
  have valid : accessValid (W (a-8)) 8 = true := by
    apply accessValid_of_nat
    · rw [W,bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at na;omega)]
      omega
    · rw [W,bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at na;omega)]
      omega
  have st := symRun_sound setCopyBlock hc.copy s hp (by
    simp only [setCopyBlock.res,Result.obligs,Oblig.all,Oblig.holds,Addr.eval,E.eval,ha,e,valid])
  let u := setCopyBlock.res.toState s
  have ur : ScanRegs u a (a-8) d n (u.getMem (W (a-8))) := by
    refine ⟨ha,?_,hd,hn,?_⟩
    · change s.getReg .x8 + 0xfffffffffffffff8#64 = _
      rw [ha,e]
    · change s.getMem (s.getReg .x8 + 0xfffffffffffffff8#64) = s.getMem (W (a-8))
      rw [ha,e]
  have upr : RegsPreserved emitUsed s u := SymState.regsPreserved rfl s _
  have u3 : u.getReg .x3 = 0x2448 := rfl
  obtain ⟨v,uv,vp,vr,vd,va,vw,vm⟩ := copy_run hc.scan (rfl : u.pc = 0x7810) ur pos lo aa ad na nd sep
  have ret := symRun_sound exitScanBlock hc.exit v vp trivial
  have x3 := (vr .x3 (by decide)).trans u3
  have p : (exitScanBlock.res.toState v).pc = 0x2448 := by
    change v.getReg .x3 &&& ~~~1#64 = _
    rw [x3]
    rfl
  have done := symRun_sound copyExitBlock hc.done _ p trivial
  have rpr : RegsPreserved emitUsed v (exitScanBlock.res.toState v) :=
    SymState.regsPreserved rfl v _
  have dpr : RegsPreserved emitUsed (exitScanBlock.res.toState v)
      (copyExitBlock.res.toState (exitScanBlock.res.toState v)) :=
    SymState.regsPreserved rfl _ _
  have all := ((upr.trans (vr.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans rpr
      (fun _ h => h) (fun _ h => h)).trans dpr (fun _ h => h) (fun _ h => h)
  refine ⟨_,((st.trans uv).trans ret).trans done,?_,all .x11 (by decide),vd,all,?_,?_⟩
  · change v.getReg .x1 &&& ~~~1#64 = _
    rw [vr .x1 (by decide)]
    rfl
  · exact fun i hi => vw i hi
  · exact fun q hq => vm q hq

/-- `emit` with the full register frame. -/
theorem emit_regs (hc : Engine im) {s : MachineState} {w p k d : Nat}
    (hp : s.pc = 0x2430) (ha : s.getReg .x11 = W (scratch k))
    (hd : s.getReg .x9 = W d) (hn : s.getReg .x10 = W (dpSpan w p k))
    (h : CellRow s w p k) (hw : 1 < w) (hk : k ≤ 11)
    (ad : d%8=0) (dl : 0xff4a40 ≤ d) (du : d+8*dpSpan w p k ≤ 0xffcf70) :
    ∃ t, Steps im s (9+10*dpSpan w p k) (9+10*dpSpan w p k) t ∧
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ t.getReg .x11 = W (scratch k) ∧
      t.getReg .x9 = W (d+8*dpSpan w p k) ∧ RegsPreserved emitUsed s t ∧
      DataAt (segment w p k) d t ∧ MemEqOutside [(d,d+8*dpSpan w p k)] s t := by
  have load := symRun_sound takeRowBlock hc.take s hp trivial
  let u := takeRowBlock.res.toState s
  have upr : RegsPreserved emitUsed s u := SymState.regsPreserved rfl s _
  obtain ⟨hn1,hn2⟩ := spanBounds w p k
  obtain ⟨t,ut,tp,t11,t9,tr,tw,tm⟩ := transfer_regs hc (s:=u) (a:=scratch k) (n:=dpSpan w p k)
    (d:=d) rfl ha hd hn hn1 (by unfold scratch;omega) (by unfold scratch;omega)
    ad (by unfold scratch MEMORY_BYTES;omega) (by unfold MEMORY_BYTES;omega)
    (.inl (by unfold scratch;omega))
  have run := load.trans ut
  change Steps im s (1+(5+10*dpSpan w p k+1+2)) (1+(5+10*dpSpan w p k+1+2)) t at run
  rw [show 1+(5+10*dpSpan w p k+1+2)=9+10*dpSpan w p k by omega] at run
  refine ⟨t,run,tp,t11.trans ha,t9,upr.trans tr (fun _ h => h) (fun _ h => h),?_,
    fun q hq => tm q hq⟩
  exact emit_segment hw (fun i hi => (tw i hi).trans (h i (by omega)))

/-! ## Counted row loop

`loop: addi x12,x11,E ; jal x1,0x2414 ; add x10,x10,x6 ; sub x6,x7,x6 ; bne x10,x5,loop`.
x10 holds the retained word count of the next row, x6 the next increment, x7 the sum of the
two alternating increments and x5 the count after the last looped row. -/

def stepCode : List (BitVec 32) := [0x00650533#32, 0x40638333#32, 0xfe5518e3#32]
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

def loopCost (w p k : Nat) := runCost w p k + 2

private theorem bv_ne {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    W x = W y ↔ x = y := by
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    rwa [W,W,bv_ofNat_toNat_of_lt hx,bv_ofNat_toNat_of_lt hy] at this
  · intro e
    rw [e]

theorem loop_row (he : Engine im) {u z : BitVec 32} {e : BitVec 12} {g : BitVec 21} {wd : Nat}
    (hc : CodeAt im a (u :: z :: stepCode))
    (du : decodeInstruction u = some (.base (.ADDI .x12 .x11 e)))
    (dz : decodeInstruction z = some (.base (.JAL .x1 g)))
    (se : signExtend12 e = -W (8*wd)) (sg : addr a 1 + signExtend21 g = 0x2414)
    (back : ((addr a 1 + 4#64) &&& ~~~1#64) = addr a 2)
    {s : MachineState} {w p k d v c L : Nat}
    (hp : s.pc = addr a 0) (r : s.getReg .x11 = W (scratch k)) (q : s.getReg .x9 = W d)
    (hn : s.getReg .x10 = W (dpSpan w p (k+1))) (h6 : s.getReg .x6 = W v)
    (h7 : s.getReg .x7 = W c) (h5 : s.getReg .x5 = W L) (hwd : widthAt w p k = wd)
    (h : CellRow s w p k) (pad : Pad s) (hw : 1 < w) (lim : w ≤ 54) (hk : k < 11)
    (ad : d%8=0) (dl : 0xff4a40 ≤ d) (dh : d+8*dpSpan w p (k+1) ≤ 0xffcf70)
    (vc : v ≤ c) (cb : c ≤ 2^32) (Lb : L < 2^32) :
    ∃ t, Steps im s (loopCost w p k) (loopCost w p k) t ∧
      t.pc = (if dpSpan w p (k+1) + v = L then addr a 5 else addr a 0) ∧
      t.getReg .x11 = W (scratch (k+1)) ∧ t.getReg .x9 = W (d+8*dpSpan w p (k+1)) ∧
      t.getReg .x10 = W (dpSpan w p (k+1) + v) ∧ t.getReg .x6 = W (c - v) ∧
      t.getReg .x7 = W c ∧ t.getReg .x5 = W L ∧
      CellRow t w p (k+1) ∧ Pad t ∧ DataAt (segment w p (k+1)) d t ∧
      MemEqOutside [(scratch (k+1),scratch (k+1)+3552),(d,d+8*dpSpan w p (k+1))] s t := by
  obtain ⟨sp1,sp2⟩ := spanBounds w p (k+1)
  have wdl : wd ≤ 54 := by rw [← hwd]; unfold widthAt; split <;> omega
  -- addi x12,x11,e
  let b := (s.setReg .x12 (s.getReg .x11 + signExtend12 e)).setPC (addr a 1)
  have sb : Steps im s 1 1 b := by
    refine Steps.step ((CodeAt.fetch_at hc 0 u rfl s hp).trans du) ?_ (Steps.refl _)
    unfold b
    rw [← addr_succ,← hp]
    rfl
  -- jal x1,0x2414
  have bl := Steps.of_jal_ra ((CodeAt.fetch_at hc 1 z rfl b rfl).trans dz)
  let l := (b.setReg .x1 (b.pc + 4#64)).setPC (b.pc + signExtend21 g)
  have lp : l.pc = 0x2414 := sg
  have l12 : l.getReg .x12 = W (scratch k - 8*widthAt w p k) := by
    change s.getReg .x11 + signExtend12 e = _
    rw [r,se,hwd,← BitVec.sub_eq_add_neg]
    exact bv_ofNat_sub (by unfold scratch;omega) (by unfold scratch;omega)
  obtain ⟨m,lm,mp,m1,m9,m11,mr,mh,mm⟩ := evaluate_regs he lp r l12 h pad hw lim hk
  have m10 : m.getReg .x10 = W (dpSpan w p (k+1)) := (mr .x10 (by decide)).trans hn
  obtain ⟨t,mt,tp,t11,t9,tr,td,tm⟩ :=
    emit_regs he mp m11 (m9.trans q) m10 mh hw hk ad dl dh
  have tp' : t.pc = a + 8#64 := by
    rw [tp,m1]
    exact back
  have sc : CodeAt im (a + 8#64) stepCode := CodeAt.sub hc 2 3 (by simp [stepCode])
  have run := symRun_reloc stepBlock step_indep sc t tp' trivial
  let x := stepBlock.res.st.toState t (stepBlock.res.pc.eval t + ((a + 8#64) - 0x1000#64))
  have t10 : t.getReg .x10 = W (dpSpan w p (k+1)) := (tr .x10 (by decide)).trans m10
  have t6 : t.getReg .x6 = W v := (tr .x6 (by decide)).trans ((mr .x6 (by decide)).trans h6)
  have t7 : t.getReg .x7 = W c := (tr .x7 (by decide)).trans ((mr .x7 (by decide)).trans h7)
  have t5 : t.getReg .x5 = W L := (tr .x5 (by decide)).trans ((mr .x5 (by decide)).trans h5)
  have sum : t.getReg .x10 + t.getReg .x6 = W (dpSpan w p (k+1) + v) := by
    rw [t10,t6,W,W,W,bv_ofNat_add]
  have x10 : x.getReg .x10 = W (dpSpan w p (k+1) + v) := by
    change t.getReg .x10 + t.getReg .x6 = _
    exact sum
  have x6 : x.getReg .x6 = W (c - v) := by
    change t.getReg .x7 - t.getReg .x6 = _
    rw [t7,t6]
    exact bv_ofNat_sub vc (by omega)
  have xp : x.pc = (if dpSpan w p (k+1) + v = L then addr a 5 else addr a 0) := by
    have hz : W (dpSpan w p (k+1) + v) = W L ↔ dpSpan w p (k+1) + v = L := bv_ne (by omega) (by omega)
    dsimp only [x,SymState.toState_pc]
    simp only [stepBlock.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,sum,t5,hz]
    split_ifs
    · show _ = a + 20#64
      exact bv_reloc_off a 8#64 0x100c#64 20#64 rfl
    · show _ = a + 0#64
      exact bv_reloc_off a 8#64 0xff8#64 0#64 rfl
  have xm : ∀ q, x.getMem q = t.getMem q := fun _ => rfl
  have n3 : stepBlock.res.steps = 3 := rfl
  have c3 : stepBlock.res.cycles = 3 := rfl
  rw [n3,c3] at run
  have all := (((sb.trans bl).trans lm).trans mt).trans run
  have lpad : Pad l := pad
  refine ⟨x,Steps.of_eq all (by unfold loopCost runCost;omega) (by unfold loopCost runCost;omega),
    xp,t11,t9,x10,x6,t7,t5,?_,?_,td,?_⟩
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
    (h : CellRow s w p lo) (pad : Pad s) (hw : 1 < w) (lim : w ≤ 54)
    (hk : lo+n ≤ 11) (ad : d%8=0) (dl : 0xff4a40 ≤ d)
    (du : d+(chunks w p lo n).length ≤ 0xffcf70) :
    ∃ t, Steps im s (groupCost w p lo n) (groupCost w p lo n) t ∧
      t.pc = addr a (3*n) ∧ RowGrp w p lo n d s t := by
  obtain ⟨t,st,tp,_,t9,tc,tz,td,tm⟩ := rows he hc n calls hp r q h pad hw lim hk ad dl du
  exact ⟨t,st,tp,t9,tc,tz,td,tm⟩

section loop
variable {u z : BitVec 32} {e : BitVec 12} {g : BitVec 21} {wd : Nat}

/-- `n` loop rows that all branch back to the loop head. -/
theorem loop_cont (he : Engine im) (hc : CodeAt im a (u :: z :: stepCode))
    (du : decodeInstruction u = some (.base (.ADDI .x12 .x11 e)))
    (dz : decodeInstruction z = some (.base (.JAL .x1 g)))
    (se : signExtend12 e = -W (8*wd)) (sg : addr a 1 + signExtend21 g = 0x2414)
    (back : ((addr a 1 + 4#64) &&& ~~~1#64) = addr a 2)
    {w p lo d v c L : Nat} (n : Nat) {s : MachineState}
    (spans : ∀ i < n, widthAt w p (lo+i) = wd ∧
      dpSpan w p (lo+i+1) + tog v c i = dpSpan w p (lo+i+2) ∧ dpSpan w p (lo+i+2) ≠ L)
    (hp : s.pc = addr a 0) (r : s.getReg .x11 = W (scratch lo)) (q : s.getReg .x9 = W d)
    (hn : s.getReg .x10 = W (dpSpan w p (lo+1))) (h6 : s.getReg .x6 = W v)
    (h7 : s.getReg .x7 = W c) (h5 : s.getReg .x5 = W L)
    (h : CellRow s w p lo) (pad : Pad s) (hw : 1 < w) (lim : w ≤ 54)
    (hk : lo+n < 11) (ad : d%8=0) (dl : 0xff4a40 ≤ d)
    (dh : d+(chunks w p lo n).length ≤ 0xffcf70) (vc : v ≤ c) (cb : c ≤ 2^32) (Lb : L < 2^32) :
    ∃ t, Steps im s (groupCost w p lo n + 2*n) (groupCost w p lo n + 2*n) t ∧
      t.pc = addr a 0 ∧ t.getReg .x11 = W (scratch (lo+n)) ∧
      t.getReg .x10 = W (dpSpan w p (lo+n+1)) ∧ t.getReg .x6 = W (tog v c n) ∧
      t.getReg .x7 = W c ∧ t.getReg .x5 = W L ∧ RowGrp w p lo n d s t := by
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
      ih (fun i hi => spans i (by omega)) (by omega) (by omega)
    obtain ⟨t,step,tp,tr,tq,t10,t6,t7,t5,th,tz,td,tm⟩ :=
      loop_row he hc du dz se sg back (k:=lo+n) up ur uq un u6 u7 u5 sp1 (uh _ (by omega) le_rfl)
        uz hw lim (by omega) (by have := chunks_len8 w p lo n; omega) (by omega) (by omega)
        (tog_le vc n) cb Lb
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
theorem loop_all (he : Engine im) (hc : CodeAt im a (u :: z :: stepCode))
    (du : decodeInstruction u = some (.base (.ADDI .x12 .x11 e)))
    (dz : decodeInstruction z = some (.base (.JAL .x1 g)))
    (se : signExtend12 e = -W (8*wd)) (sg : addr a 1 + signExtend21 g = 0x2414)
    (back : ((addr a 1 + 4#64) &&& ~~~1#64) = addr a 2)
    {w p lo d v c L : Nat} (n : Nat) {s : MachineState}
    (spans : ∀ i < n, widthAt w p (lo+i) = wd ∧
      dpSpan w p (lo+i+1) + tog v c i = dpSpan w p (lo+i+2) ∧ dpSpan w p (lo+i+2) ≠ L)
    (last : widthAt w p (lo+n) = wd ∧ dpSpan w p (lo+n+1) + tog v c n = L)
    (hp : s.pc = addr a 0) (r : s.getReg .x11 = W (scratch lo)) (q : s.getReg .x9 = W d)
    (hn : s.getReg .x10 = W (dpSpan w p (lo+1))) (h6 : s.getReg .x6 = W v)
    (h7 : s.getReg .x7 = W c) (h5 : s.getReg .x5 = W L)
    (h : CellRow s w p lo) (pad : Pad s) (hw : 1 < w) (lim : w ≤ 54)
    (hk : lo+n < 11) (ad : d%8=0) (dl : 0xff4a40 ≤ d)
    (dh : d+(chunks w p lo (n+1)).length ≤ 0xffcf70) (vc : v ≤ c) (cb : c ≤ 2^32) (Lb : L < 2^32) :
    ∃ t, Steps im s (groupCost w p lo (n+1) + 2*(n+1)) (groupCost w p lo (n+1) + 2*(n+1)) t ∧
      t.pc = addr a 5 ∧ t.getReg .x11 = W (scratch (lo+(n+1))) ∧ RowGrp w p lo (n+1) d s t := by
  rw [chunks,List.length_append,segment_length hw] at dh
  obtain ⟨sp1,sp2⟩ := last
  obtain ⟨u',su,up,ur,un,u6,u7,u5,uq,uh,uz,ut,um⟩ :=
    loop_cont he hc du dz se sg back n spans hp r q hn h6 h7 h5 h pad hw lim hk ad dl (by omega)
      vc cb Lb
  obtain ⟨t,step,tp,tr,tq,t10,t6,t7,t5,th,tz,td,tm⟩ :=
    loop_row he hc du dz se sg back (k:=lo+n) up ur uq un u6 u7 u5 sp1 (uh _ (by omega) le_rfl)
      uz hw lim (by omega) (by have := chunks_len8 w p lo n; omega) (by omega) (by omega)
      (tog_le vc n) cb Lb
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

/-! ## Link T3 (our S1/P4): constant-step row loop

`loop: addi x12,x11,E ; jal x1,0x2414 ; addi x10,x10,21 ; bne x10,x5,loop`.
x10 holds the retained word count of the next row (it grows by 21 per row) and x5 the count after
the last looped row. -/

def stepKCode : List (BitVec 32) := [0x01550513#32, 0xfe551ae3#32]
shrincs_block stepKBlock := symRun {} stepKCode 0x1000#64 3

theorem stepK_indep : allPcIndep stepKCode = true := by decide

def loopKCost (w p k : Nat) := runCost w p k + 1

theorem loopK_row (he : Engine im) {u z : BitVec 32} {e : BitVec 12} {g : BitVec 21} {wd : Nat}
    (hc : CodeAt im a (u :: z :: stepKCode))
    (du : decodeInstruction u = some (.base (.ADDI .x12 .x11 e)))
    (dz : decodeInstruction z = some (.base (.JAL .x1 g)))
    (se : signExtend12 e = -W (8*wd)) (sg : addr a 1 + signExtend21 g = 0x2414)
    (back : ((addr a 1 + 4#64) &&& ~~~1#64) = addr a 2)
    {s : MachineState} {w p k d L : Nat}
    (hp : s.pc = addr a 0) (r : s.getReg .x11 = W (scratch k)) (q : s.getReg .x9 = W d)
    (hn : s.getReg .x10 = W (dpSpan w p (k+1))) (h5 : s.getReg .x5 = W L)
    (hwd : widthAt w p k = wd)
    (h : CellRow s w p k) (pad : Pad s) (hw : 1 < w) (lim : w ≤ 54) (hk : k < 11)
    (ad : d%8=0) (dl : 0xff4a40 ≤ d) (dh : d+8*dpSpan w p (k+1) ≤ 0xffcf70) (Lb : L < 2^32) :
    ∃ t, Steps im s (loopKCost w p k) (loopKCost w p k) t ∧
      t.pc = (if dpSpan w p (k+1) + 21 = L then addr a 4 else addr a 0) ∧
      t.getReg .x11 = W (scratch (k+1)) ∧ t.getReg .x9 = W (d+8*dpSpan w p (k+1)) ∧
      t.getReg .x10 = W (dpSpan w p (k+1) + 21) ∧ t.getReg .x5 = W L ∧
      CellRow t w p (k+1) ∧ Pad t ∧ DataAt (segment w p (k+1)) d t ∧
      MemEqOutside [(scratch (k+1),scratch (k+1)+3552),(d,d+8*dpSpan w p (k+1))] s t := by
  obtain ⟨sp1,sp2⟩ := spanBounds w p (k+1)
  have wdl : wd ≤ 54 := by rw [← hwd]; unfold widthAt; split <;> omega
  -- addi x12,x11,e
  let b := (s.setReg .x12 (s.getReg .x11 + signExtend12 e)).setPC (addr a 1)
  have sb : Steps im s 1 1 b := by
    refine Steps.step ((CodeAt.fetch_at hc 0 u rfl s hp).trans du) ?_ (Steps.refl _)
    unfold b
    rw [← addr_succ,← hp]
    rfl
  -- jal x1,0x2414
  have bl := Steps.of_jal_ra ((CodeAt.fetch_at hc 1 z rfl b rfl).trans dz)
  let l := (b.setReg .x1 (b.pc + 4#64)).setPC (b.pc + signExtend21 g)
  have lp : l.pc = 0x2414 := sg
  have l12 : l.getReg .x12 = W (scratch k - 8*widthAt w p k) := by
    change s.getReg .x11 + signExtend12 e = _
    rw [r,se,hwd,← BitVec.sub_eq_add_neg]
    exact bv_ofNat_sub (by unfold scratch;omega) (by unfold scratch;omega)
  obtain ⟨m,lm,mp,m1,m9,m11,mr,mh,mm⟩ := evaluate_regs he lp r l12 h pad hw lim hk
  have m10 : m.getReg .x10 = W (dpSpan w p (k+1)) := (mr .x10 (by decide)).trans hn
  obtain ⟨t,mt,tp,t11,t9,tr,td,tm⟩ :=
    emit_regs he mp m11 (m9.trans q) m10 mh hw hk ad dl dh
  have tp' : t.pc = a + 8#64 := by
    rw [tp,m1]
    exact back
  have sc : CodeAt im (a + 8#64) stepKCode := CodeAt.sub hc 2 2 (by simp [stepKCode])
  have run := symRun_reloc stepKBlock stepK_indep sc t tp' trivial
  let x := stepKBlock.res.st.toState t (stepKBlock.res.pc.eval t + ((a + 8#64) - 0x1000#64))
  have t10 : t.getReg .x10 = W (dpSpan w p (k+1)) := (tr .x10 (by decide)).trans m10
  have t5 : t.getReg .x5 = W L := (tr .x5 (by decide)).trans ((mr .x5 (by decide)).trans h5)
  have sum : t.getReg .x10 + 21#64 = W (dpSpan w p (k+1) + 21) := by
    rw [t10,show (21#64 : BitVec 64) = W 21 from rfl,W,W,bv_ofNat_add]
  have x10 : x.getReg .x10 = W (dpSpan w p (k+1) + 21) := by
    change t.getReg .x10 + 21#64 = _
    exact sum
  have xp : x.pc = (if dpSpan w p (k+1) + 21 = L then addr a 4 else addr a 0) := by
    have hz : W (dpSpan w p (k+1) + 21) = W L ↔ dpSpan w p (k+1) + 21 = L :=
      bv_ne (by omega) (by omega)
    dsimp only [x,SymState.toState_pc]
    simp only [stepKBlock.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,sum,t5,hz]
    split_ifs
    · show _ = a + 16#64
      exact bv_reloc_off a 8#64 0x1008#64 16#64 rfl
    · show _ = a + 0#64
      exact bv_reloc_off a 8#64 0xff8#64 0#64 rfl
  have xm : ∀ q, x.getMem q = t.getMem q := fun _ => rfl
  have n2 : stepKBlock.res.steps = 2 := rfl
  have c2 : stepKBlock.res.cycles = 2 := rfl
  rw [n2,c2] at run
  have all := (((sb.trans bl).trans lm).trans mt).trans run
  have lpad : Pad l := pad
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
variable {u z : BitVec 32} {e : BitVec 12} {g : BitVec 21} {wd : Nat}

/-- `n` constant-step loop rows that all branch back to the loop head. -/
theorem loopK_cont (he : Engine im) (hc : CodeAt im a (u :: z :: stepKCode))
    (du : decodeInstruction u = some (.base (.ADDI .x12 .x11 e)))
    (dz : decodeInstruction z = some (.base (.JAL .x1 g)))
    (se : signExtend12 e = -W (8*wd)) (sg : addr a 1 + signExtend21 g = 0x2414)
    (back : ((addr a 1 + 4#64) &&& ~~~1#64) = addr a 2)
    {w p lo d L : Nat} (n : Nat) {s : MachineState}
    (spans : ∀ i < n, widthAt w p (lo+i) = wd ∧
      dpSpan w p (lo+i+1) + 21 = dpSpan w p (lo+i+2) ∧ dpSpan w p (lo+i+2) ≠ L)
    (hp : s.pc = addr a 0) (r : s.getReg .x11 = W (scratch lo)) (q : s.getReg .x9 = W d)
    (hn : s.getReg .x10 = W (dpSpan w p (lo+1))) (h5 : s.getReg .x5 = W L)
    (h : CellRow s w p lo) (pad : Pad s) (hw : 1 < w) (lim : w ≤ 54)
    (hk : lo+n < 11) (ad : d%8=0) (dl : 0xff4a40 ≤ d)
    (dh : d+(chunks w p lo n).length ≤ 0xffcf70) (Lb : L < 2^32) :
    ∃ t, Steps im s (groupCost w p lo n + n) (groupCost w p lo n + n) t ∧
      t.pc = addr a 0 ∧ t.getReg .x11 = W (scratch (lo+n)) ∧
      t.getReg .x10 = W (dpSpan w p (lo+n+1)) ∧ t.getReg .x5 = W L ∧ RowGrp w p lo n d s t := by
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
      ih (fun i hi => spans i (by omega)) (by omega) (by omega)
    obtain ⟨t,step,tp,tr,tq,t10,t5,th,tz,td,tm⟩ :=
      loopK_row he hc du dz se sg back (k:=lo+n) up ur uq un u5 sp1 (uh _ (by omega) le_rfl)
        uz hw lim (by omega) (by have := chunks_len8 w p lo n; omega) (by omega) (by omega) Lb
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
theorem loopK_all (he : Engine im) (hc : CodeAt im a (u :: z :: stepKCode))
    (du : decodeInstruction u = some (.base (.ADDI .x12 .x11 e)))
    (dz : decodeInstruction z = some (.base (.JAL .x1 g)))
    (se : signExtend12 e = -W (8*wd)) (sg : addr a 1 + signExtend21 g = 0x2414)
    (back : ((addr a 1 + 4#64) &&& ~~~1#64) = addr a 2)
    {w p lo d L : Nat} (n : Nat) {s : MachineState}
    (spans : ∀ i < n, widthAt w p (lo+i) = wd ∧
      dpSpan w p (lo+i+1) + 21 = dpSpan w p (lo+i+2) ∧ dpSpan w p (lo+i+2) ≠ L)
    (last : widthAt w p (lo+n) = wd ∧ dpSpan w p (lo+n+1) + 21 = L)
    (hp : s.pc = addr a 0) (r : s.getReg .x11 = W (scratch lo)) (q : s.getReg .x9 = W d)
    (hn : s.getReg .x10 = W (dpSpan w p (lo+1))) (h5 : s.getReg .x5 = W L)
    (h : CellRow s w p lo) (pad : Pad s) (hw : 1 < w) (lim : w ≤ 54)
    (hk : lo+n < 11) (ad : d%8=0) (dl : 0xff4a40 ≤ d)
    (dh : d+(chunks w p lo (n+1)).length ≤ 0xffcf70) (Lb : L < 2^32) :
    ∃ t, Steps im s (groupCost w p lo (n+1) + (n+1)) (groupCost w p lo (n+1) + (n+1)) t ∧
      t.pc = addr a 4 ∧ t.getReg .x11 = W (scratch (lo+(n+1))) ∧ RowGrp w p lo (n+1) d s t := by
  rw [chunks,List.length_append,segment_length hw] at dh
  obtain ⟨sp1,sp2⟩ := last
  obtain ⟨u',su,up,ur,un,u5,uq,uh,uz,ut,um⟩ :=
    loopK_cont he hc du dz se sg back n spans hp r q hn h5 h pad hw lim hk ad dl (by omega) Lb
  obtain ⟨t,step,tp,tr,tq,t10,t5,th,tz,td,tm⟩ :=
    loopK_row he hc du dz se sg back (k:=lo+n) up ur uq un u5 sp1 (uh _ (by omega) le_rfl)
      uz hw lim (by omega) (by have := chunks_len8 w p lo n; omega) (by omega) (by omega) Lb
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

end ShrincsGolfCandidate.S2769.Machine.DpBoot
