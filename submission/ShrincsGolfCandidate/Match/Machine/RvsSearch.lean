-- Modified 2026-12-16 (Yukon, link A1): never-executed nop padding removed; base hashsmasher420 PR 979 (4553fa5f), itself from matejbester PR 974.
import ShrincsGolfCandidate.Match.Machine.SignTop
import ShrincsGolfCandidate.Match.Machine.RvsRead
import ShrincsGolfCandidate.Match.Machine.RvsChains
set_option debug.skipKernelTC true

/-!
# F-tree search loop (`RvsSearch.lean`)

Glue at `0xa11c` connecting `Sr.UO.Guard.Grid.Route.root_run`,
`Route.Waiting.offers` (with `x3 = 0xa398`), `Reader`, `Route.Waiting.restart`,
and `Route.restart_env` to simulate `tryP` / `fullUP` through exhaustion (`0xa3d0`)
or a candidate pair of 1-based indices (`0xa4ac`).
-/

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (Node)
open Sr Sr.Packed Sr.UO Sr.UO.Guard.Grid
open Ntt.Pass (w)
open Starts (Parts)

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

/-- F-tree search glue linked at `0xa11c` (173 words ≤ 4096):
- `0xa11c` (word   0): `jal x0, +0x4000` (`0xa3d0`, root exhaustion)
- `0xa120` (word   1): `jal x0, +0x0274` (`0xa394`, enter shared offer reader)
- `0xa124` (10 words): `nop`
- `0xa14c` (word  12): `jal x0, -0x0270` (`0x9edc`, `Reader.more` -> next refill)
- `0xa150` (143 words): never-executed hole holding `rereadCode` (`0xa150`),
  `carryCode` (`0xa1b4`), `chainsCode` (`0xa218`) and one `nop` (`0xa388`)
- `0xa38c` (word 156): `jal x0, +0x3d90` (`0xa3d0`, `Reader.lost` -> offer failure)
- `0xa390` (word 157): `nop`
- `0xa394` (word 158): `jal x3, -0x9920` (`0x1edc` = `rootPC`, sets `x3 = 0xa398`)
- `0xa398` (13 words): recover 1-based `(x+1, y+1)` into `(x24, x25)`
- `0xa3cc` (word 172): `jal x0, +0x47cc` (`0xa4ac`, exit to twins check) -/
def searchCode : List (BitVec 32) :=
  [0x2b40006f#32, 0x2740006f#32] ++
  List.replicate 10 19#32 ++
  [0xd91ff06f#32] ++
  (rereadCode ++ carryCode ++ chainsCode ++ [19#32]) ++
  [0x0440006f#32, 19#32, 0xb49f71ef#32] ++
  [0x419a82b3#32, 0x01800313#32, 0x0262d2b3#32, 0xfff28293#32,
   0x080db303#32, 0x088db383#32, 0x020d8e13#32, 0x01c38863#32,
   0x00028393#32, 0x00030293#32, 0x00038313#32, 0x00128c93#32,
   0x00130c13#32, 0x0e00006f#32]

theorem search_fits : searchCode.length ≤ 173 := by decide

/-- The hole words 13..155 are the three linked slots (reread, carry, chains). -/
theorem search_hole : (searchCode.drop 13).take 142 =
    Signer.pad 25 rereadCode ++ (carryCode ++ Signer.pad 92 chainsCode) := by decide

namespace RvsSearch

private abbrev hitIdxCode : List (BitVec 32) :=
  [0x419a82b3#32, 0x01800313#32, 0x0262d2b3#32, 0xfff28293#32,
   0x080db303#32, 0x088db383#32, 0x020d8e13#32, 0x01c38863#32]

private abbrev hitSwapCode : List (BitVec 32) :=
  [0x00028393#32, 0x00030293#32, 0x00038313#32]

private abbrev hitIncCode : List (BitVec 32) :=
  [0x00128c93#32, 0x00130c13#32]

shrincs_block hitIdxBlk := symRun {} hitIdxCode 0xa398#64 8
shrincs_block hitSwapBlk := symRun {} hitSwapCode 0xa3b8#64 3
shrincs_block hitIncBlk := symRun {} hitIncCode 0xa3c4#64 2

private theorem searchCode_idx_eq :
    (searchCode.drop 159).take 8 = hitIdxCode := by decide
private theorem searchCode_swap_eq :
    (searchCode.drop 167).take 3 = hitSwapCode := by decide
private theorem searchCode_inc_eq :
    (searchCode.drop 170).take 2 = hitIncCode := by decide

private theorem exhaust_jump {im : Image} (hc : CodeAt im 0xa11c searchCode)
    {s : MachineState} (pc : s.pc = 0xa11c) :
    Steps im s 1 1 (s.setPC 0xa3d0) := by
  have hf : fetch im s = some (.base (.JAL .x0 0x0002b4#21)) :=
    (CodeAt.fetch_at hc 0 0x2b40006f#32 rfl s (by rw [pc]; rfl)).trans rfl
  have run := Steps.of_j hf
  rw [pc] at run
  exact run

private theorem more_jump {im : Image} (hc : CodeAt im 0xa11c searchCode)
    {s : MachineState} (pc : s.pc = 0xa14c) :
    Steps im s 1 1 (s.setPC 0x9edc) := by
  have hf : fetch im s = some (.base (.JAL .x0 0x1ffd90#21)) :=
    (CodeAt.fetch_at hc 12 0xd91ff06f#32 rfl s (by rw [pc]; rfl)).trans rfl
  have run := Steps.of_j hf
  rw [pc] at run
  exact run

private theorem lost_jump {im : Image} (hc : CodeAt im 0xa11c searchCode)
    {s : MachineState} (pc : s.pc = 0xa38c) :
    Steps im s 1 1 (s.setPC 0xa3d0) := by
  have hf : fetch im s = some (.base (.JAL .x0 0x000044#21)) :=
    (CodeAt.fetch_at hc 156 0x0440006f#32 rfl s (by rw [pc]; rfl)).trans rfl
  have run := Steps.of_j hf
  rw [pc] at run
  exact run

private theorem win_jump {im : Image} (hc : CodeAt im 0xa11c searchCode)
    {s : MachineState} (pc : s.pc = 0xa3cc) :
    Steps im s 1 1 (s.setPC 0xa4ac) := by
  have hf : fetch im s = some (.base (.JAL .x0 0x0000e0#21)) :=
    (CodeAt.fetch_at hc 172 0x0e00006f#32 rfl s (by rw [pc]; rfl)).trans rfl
  have run := Steps.of_j hf
  rw [pc] at run
  exact run

private theorem offer_enter {im : Image} (hc : CodeAt im 0xa11c searchCode)
    {s : MachineState} (pc : s.pc = 0xa120) :
    Steps im s 2 2 ((s.setReg .x3 0xa398).setPC rootPC) := by
  have hf1 : fetch im s = some (.base (.JAL .x0 0x000274#21)) :=
    (CodeAt.fetch_at hc 1 0x2740006f#32 rfl s (by rw [pc]; rfl)).trans rfl
  have st1 : Steps im s 1 1 (s.setPC 0xa394) := by
    have run := Steps.of_j hf1
    rw [pc] at run
    exact run
  let u := s.setPC 0xa394
  have hpcu : u.pc = 0xa394 := rfl
  have hf2 : fetch im u = some (.base (.JAL .x3 0x1f7b48#21)) :=
    (CodeAt.fetch_at hc 158 0xb49f71ef#32 rfl u hpcu).trans rfl
  have hs2 : ordinaryStep u (.base (.JAL .x3 0x1f7b48#21)) =
      some ((s.setReg .x3 0xa398).setPC rootPC) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hpcu]
    rfl
  exact st1.trans (Steps.step hf2 hs2 (Steps.refl _))

private theorem index_eq {p b : Word} {B y : Nat}
    (base : b + 24#64 = BitVec.ofNat 64 B)
    (ptr : p = BitVec.ofNat 64 (B + 24 * y)) (hy : y < 65536) :
    (p - b) / 24#64 + 18446744073709551615#64 = BitVec.ofNat 64 y := by
  have h : p - b = BitVec.ofNat 64 (24 * (y + 1)) := by
    rw [ptr, BitVec.ofNat_add, ← base, Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]
    rw [BitVec.add_assoc, BitVec.add_comm (24#64), BitVec.add_comm b, BitVec.add_sub_cancel]
  have div : (p - b) / 24#64 = BitVec.ofNat 64 (y + 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [h, BitVec.toNat_udiv, bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega : y + 1 < 2 ^ 64)]
    exact Nat.mul_div_cancel_left _ (by decide : 0 < 24)
  rw [div, ofN_dec]

private theorem hit_exit {im : Image} (hc : CodeAt im 0xa11c searchCode) (rd : Reader im)
    {s : MachineState} (pc : s.pc = hitPC) (link : s.getReg .x3 = 0xa398) {B st e y : Nat}
    (base : s.getReg .x25 + 24#64 = BitVec.ofNat 64 B)
    (ptr : s.getReg .x21 = BitVec.ofNat 64 (B + 24 * y)) (hy : y < 65536)
    (ubase : s.getReg .x27 = BitVec.ofNat 64 UB)
    (fixed : ub s 128 = BitVec.ofNat 64 e) (dest : ub s 136 = BitVec.ofNat 64 (ptU st)) :
    ∃ t n, n ≤ 16 ∧ Steps im s n (n + 3) t ∧ t.pc = 0xa4ac ∧
      t.getReg .x24 = w ((prU st e y).1 + 1) ∧ t.getReg .x25 = w ((prU st e y).2 + 1) ∧
      RegsPreserved Retry.hitClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have pre : Steps im s 2 2 (s.setPC 0xa398) := rd.hit s pc link
  have cIdx : CodeAt im 0xa398 hitIdxCode := by
    have h := CodeAt.sub hc 159 8 (by decide)
    rw [searchCode_idx_eq] at h
    exact h
  have cSwap : CodeAt im 0xa3b8 hitSwapCode := by
    have h := CodeAt.sub hc 167 3 (by decide)
    rw [searchCode_swap_eq] at h
    exact h
  have cInc : CodeAt im 0xa3c4 hitIncCode := by
    have h := CodeAt.sub hc 170 2 (by decide)
    rw [searchCode_inc_eq] at h
    exact h
  have ubase' : (s.setPC 0xa398).getReg .x27 = BitVec.ofNat 64 UB := ubase
  have run : Steps im s 10 13 (hitIdxBlk.res.toState (s.setPC 0xa398)) :=
    pre.trans (symRun_sound hitIdxBlk cIdx (s.setPC 0xa398) rfl (by
      simp only [Result.obligs, hitIdxBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ubase']
      decide))
  let u := hitIdxBlk.res.toState (s.setPC 0xa398)
  have ys : u.getReg .x5 = BitVec.ofNat 64 y := index_eq base ptr hy
  have es : u.getReg .x6 = BitVec.ofNat 64 e := by
    change s.getMem (s.getReg .x27 + 128#64) = _
    rw [ubase]; exact fixed
  have side : u.pc = if st % 2 = 1 then 0xa3c4 else 0xa3b8 := by
    simp only [u, Result.toState_pc, hitIdxBlk.res, E.eval, CmpOp.eval, beq_iff_eq]
    change (if s.getMem (s.getReg .x27 + 136#64) = s.getReg .x27 + 32#64 then _ else _) = _
    rw [ubase]
    change (if ub s 136 = _ then _ else _) = _
    rw [dest]
    unfold ptU
    split <;> decide
  have g : RegsPreserved Retry.hitClob s u := SymState.regsPreserved rfl (s.setPC 0xa398) _
  have mem : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl (s.setPC 0xa398) _
  change Steps im s 10 13 u at run
  generalize u = v at ys es side g mem run
  by_cases odd : st % 2 = 1
  · rw [if_pos odd] at side
    have finish := symRun_sound hitIncBlk cInc v side trivial
    have jmp := win_jump hc (s := hitIncBlk.res.toState v) rfl
    refine ⟨_, 13, by decide, (run.trans finish).trans jmp, rfl, ?_, ?_,
      g.trans (SymState.regsPreserved (clob := Retry.hitClob) rfl v _) (by decide) (by decide),
      fun a => mem a⟩
    · change v.getReg .x6 + 1#64 = _
      rw [es, prU, if_pos odd, w, BitVec.ofNat_add]
    · change v.getReg .x5 + 1#64 = _
      rw [ys, prU, if_pos odd, w, BitVec.ofNat_add]
  · rw [if_neg odd] at side
    have swap := symRun_sound hitSwapBlk cSwap v side trivial
    have finish := symRun_sound hitIncBlk cInc _
      (show (hitSwapBlk.res.toState v).pc = 0xa3c4 from rfl) trivial
    have jmp := win_jump hc (s := hitIncBlk.res.toState (hitSwapBlk.res.toState v)) rfl
    have g' : RegsPreserved Retry.hitClob v (hitSwapBlk.res.toState v) :=
      SymState.regsPreserved rfl v _
    refine ⟨_, 16, le_rfl, ((run.trans swap).trans finish).trans jmp, rfl, ?_, ?_,
      (g.trans (c := Retry.hitClob) g' (by decide) (by decide)).trans
        (SymState.regsPreserved (clob := Retry.hitClob) rfl _ _) (by decide) (by decide),
      fun a => mem a⟩
    · change v.getReg .x5 + 1#64 = _
      rw [ys, prU, if_neg odd, w, BitVec.ofNat_add]
    · change v.getReg .x6 + 1#64 = _
      rw [es, prU, if_neg odd, w, BitVec.ofNat_add]

/-! ### Framing helpers -/

private theorem frame_writes {s t : MachineState} (h : Route.Frame s t) :
    MemEqOutside searchWrites s t := by
  intro a ha
  apply h.mem
  simp only [searchWrites, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true] at ha
  rintro (h1 | h2 | ⟨k, hk, h3, h4⟩)
  · omega
  · omega
  · unfold stateAddr at h3 h4; omega

private theorem root_writes {s t : MachineState} (h : MemEqOutside (rootRange 0xf90000) s t) :
    MemEqOutside searchWrites s t := by
  intro a ha
  apply h
  simp only [searchWrites, rootRange, UB, stateAddr, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true] at ha ⊢
  omega

private theorem frame_ub {s t : MachineState} (h : Route.Frame s t) {k : Nat} (hk : k ≤ 120) :
    ub t k = ub s k := by
  apply h.mem
  rw [bv_ofNat_toNat_of_lt (by unfold UB; omega)]
  rintro (h1 | h2 | ⟨j, hj, h3, h4⟩) <;> simp only [UB, stateAddr] at * <;> omega

private theorem frame_offerFix {U : Up} {s t : MachineState}
    (h : Route.Frame s t) (fx : OfferFix U s) : OfferFix U t := by
  refine ⟨(frame_ub h (by decide)).trans fx.hd, (frame_ub h (by decide)).trans fx.tree,
    (frame_ub h (by decide)).trans fx.z6, (frame_ub h (by decide)).trans fx.z7,
    (frame_ub h (by decide)).trans fx.cr, (frame_ub h (by decide)).trans fx.m, fx.addr, ?_⟩
  apply Link.ro_frame fx.ro (frame_writes h)
  simp only [searchWrites, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  decide

private theorem root_offerFix {U : Up} {s t : MachineState}
    (mem : MemEqOutside (rootRange 0xf90000) s t) (fx : OfferFix U s) : OfferFix U t := by
  have keep (z : Nat) (hz : z < 16 ∨ 48 ≤ z ∧ z < 64 ∨ 96 ≤ z ∧ z < 112) :
      ub t z = ub s z := by
    apply mem
    rw [bv_ofNat_toNat_of_lt (by unfold UB; omega)]
    simp only [UB, rootRange, stateAddr, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true]
    omega
  refine ⟨(keep _ (by decide)).trans fx.hd, (keep _ (by decide)).trans fx.tree,
    (keep _ (by decide)).trans fx.z6, (keep _ (by decide)).trans fx.z7,
    (keep _ (by decide)).trans fx.cr, (keep _ (by decide)).trans fx.m, fx.addr, ?_⟩
  apply Link.ro_frame fx.ro mem
  simp only [UB, rootRange, stateAddr, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true]
  decide

private theorem root_desc {u : Nat} {s t : MachineState} (hu : 4 ≤ u) (hv : u ≤ 6)
    (desc : Descriptors u s) (mem : MemEqOutside (rootRange 0xf90000) s t) :
    Descriptors u t := by
  refine Walk.rows_keep hu hv desc fun k hk n hn => ?_
  apply Route.offer_mem mem
  unfold stateAddr; omega

private theorem root_children {u m n₀ : Nat} {l r : Tr} {s t : MachineState} {h : HalfP}
    (hu : 4 ≤ u) (hv : u ≤ 6) (shape : Guard.Describes u 0 (.join m n₀ l r))
    (live : Route.Live u m n₀ l r 1 [] s h)
    (mem : MemEqOutside (rootRange 0xf90000) s t) :
    Route.StateAt u t l 2 h.l ∧ Route.StateAt u t r 3 h.r := by
  have keep := Route.offer_mem mem
  obtain ⟨kids, same⟩ := Route.high_from (first := 2) (s := s) (t := t) (by decide) le_rfl hu hv
    (fun z zl zh => keep z (by unfold stateAddr; omega))
  have lim : 4 ≤ 2 ^ (u + 4) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ u + 4)
  have sl : Guard.Describes u (2 * 1).log2 l := shape.2.2.1
  have sr : Guard.Describes u (2 * 1 + 1).log2 r := shape.2.2.2
  obtain ⟨⟨_, _, _, _, al, ar⟩, ev, ix⟩ := live
  exact ⟨al.move hu hv (by decide) sl ev.2.2.2.1 ix.2.2.1 (kids _ le_rfl (by omega))
      (fun j sub => same j sub.geZ),
    ar.move hu hv (by decide) sr ev.2.2.2.2 ix.2.2.2 (kids _ (by decide) (by omega))
      (fun j sub => same j (by have := sub.geZ; omega))⟩

private theorem upOK_parentF (gd : GoodDigest) {cr : Nat} (hcr : cr < htCarryT 0) :
    UpOK (parentF gd cr) := by
  refine ⟨show 0 ≤ 0 ∧ 0 < 4 by decide, ?_, ?_,
    show RO_META % 8 = 0 ∧ RO_META + 128 ≤ 2 ^ 24 by decide⟩
  · change gd.pos.lf0.val < 4096
    have := gd.pos.lf0.isLt
    have : htN 0 = 512 := rfl
    omega
  · change cr < 2 ^ 64
    have : htCarryT 0 < 2 ^ 64 := by decide
    omega

private theorem even_step_le {m n₀ : Nat} {l r : Tr} {h : HalfP}
    (ev : Even (.join m n₀ l r) (.join [] h.l h.r h.s h.q)) :
    h.s ≤ l.cap + r.cap := by
  obtain ⟨_, ll, lr, el, er⟩ := ev
  have hl := Z.Even.capZ el
  have hr := Z.Even.capZ er
  omega

private theorem rem_step {u m n₀ : Nat} {l r : Tr} {h b : HalfP} {fee : Nat}
    (evh : Even (.join m n₀ l r) (.join [] h.l h.r h.s h.q))
    (evb : Even (.join m n₀ l r) (.join [] b.l b.r b.s b.q))
    (hfee : fee + Route.amount Route.price (u + 3) h ≤ Route.amount Route.price (u + 3) b + 32) :
    fee + (Route.remaining (u + 2) l b.l + Route.remaining (u + 2) r b.r) ≤
      Route.remaining (u + 2) l h.l + Route.remaining (u + 2) r h.r + 32 := by
  have hlh := Route.paid_le (w := Route.price) (k := u + 2) evh.2.2.2.1
  have hrh := Route.paid_le (w := Route.price) (k := u + 2) evh.2.2.2.2
  have hlb := Route.paid_le (w := Route.price) (k := u + 2) evb.2.2.2.1
  have hrb := Route.paid_le (w := Route.price) (k := u + 2) evb.2.2.2.2
  simp only [Route.remaining, Route.amount, show u + 3 - 1 = u + 2 by omega] at hfee ⊢
  omega

/-! ### `tryP` simulation -/

private def tryBudget (u : Nat) (l r : Tr) (f n j : Nat) (h : HalfP) : Nat :=
  Route.remaining (u + 2) l h.l + Route.remaining (u + 2) r h.r +
  80 * f + 58 * n + 13800 * (j + 1) + 58 * max l.cap r.cap + 300

private def TryPost (u m n₀ : Nat) (l r : Tr) (cr : Nat) (s : MachineState) (n : Nat) (h : HalfP)
    (t : MachineState) (z : Answer) (_cost blocks : Nat) : Prop :=
  MemEqOutside searchWrites s t ∧
  blocks + Route.amount ftsWeight (u + 3) h ≤ (Tr.join m n₀ l r).lazyHard ftsWeight (u + 3) + n ∧
  ((t.pc = 0xa3d0 ∧ z = none) ∨ ∃ a b x y ans,
    Candidate u t a b x y ∧ z = chosen a b x y ans ∧
    WDigs t ((decodeHWotsTarget 0 cr ans).getD []) (htL 0))

private theorem try_run {im : Image} (hc : CodeAt im 0xa11c searchCode) (rd : Reader im)
    (hw : Walk.At im) (hr : Route.At im) (hb : Guard.Blocks im)
    {gd : GoodDigest} {o : FtsSignP.OwnerOut} {cr m n₀ : Nat} {l r : Tr}
    (eq : ftsShape gd.pos.uLog = .join m n₀ l r)
    (shape : Guard.Describes gd.pos.uLog 0 (.join m n₀ l r))
    (hcr : cr < htCarryT 0) :
    ∀ (f : Nat) {s : MachineState} {n j : Nat} {h : HalfP},
      Walk.Env s gd.pos.uLog gd.pos.nat o.1 (gd.ch.digits 0) →
      s.pc = 0x9edc → Here s 1 →
      Route.Live gd.pos.uLog m n₀ l r 1 [] s h → h.q = [] →
      OfferFix (parentF gd cr) s →
      ub s 112 = w n → ub s 120 = w j →
      1 ≤ n → n < 2 ^ 32 → j < 2 ^ 32 →
      l.cap + r.cap < f + h.s →
      let u := gd.pos.uLog
      let ctx := Route.context u gd.pos.nat o.1 (gd.ch.digits 0)
        (htTree 0 gd.pos.nat) (gd.pos.leafAt 0)
      Amt im s (tryP ctx (accU (skipOK 0) 0 cr) m l r (u + 3) f n j h)
        (tryBudget u l r f n j h)
        (TryPost u m n₀ l r cr s n h) := by
  intro f
  induction f with
  | zero =>
    intro s n j h _ _ _ live _ _ _ _ _ _ _ fuel
    have := even_step_le live.even
    omega
  | succ f ih =>
    intro s n j h env pc here live empty fix offers skips nz hn hj fuel
    dsimp only
    set u := gd.pos.uLog
    set ctx := Route.context u gd.pos.nat o.1 (gd.ch.digits 0)
      (htTree 0 gd.pos.nat) (gd.pos.leafAt 0)
    rw [tryP]
    have rrun := Route.root_run (tree := htTree 0 gd.pos.nat) (lf := gd.pos.leafAt 0)
      hr hw hb shape env pc here live empty
    change Amt im s (fillP m (nextP ctx l (u + 3 - 1) 0) (nextP ctx r (u + 3 - 1) 1)
      (l.cap + r.cap) h) (Route.fillCost u l r h) (Route.RootResult u m n₀ l r s h) at rrun
    refine Amt.bind rrun (by unfold Route.fillCost tryBudget; omega) ?_
    rintro u₁ ⟨ok, b⟩ fee₁ blocks₁ le₁ post₁
    have hblk := post₁.2.1
    dsimp only at hblk
    have htr := post₁.1
    have w1 : MemEqOutside searchWrites s u₁ := frame_writes htr.frame
    have env₁ := htr.frame.env env
    have fix₁ := frame_offerFix htr.frame fix
    have off₁ : ub u₁ 112 = w n := (frame_ub htr.frame (by decide)).trans offers
    have sk₁ : ub u₁ 120 = w j := (frame_ub htr.frame (by decide)).trans skips
    cases ok with
    | false =>
      have res := post₁.2.2
      simp only [Bool.false_eq_true, if_false, restUP] at res ⊢
      obtain ⟨pu, _, live₁⟩ := res
      have blkLe : blocks₁ + Route.amount ftsWeight (u + 3) h ≤
          (Tr.join m n₀ l r).lazyHard ftsWeight (u + 3) := by
        simpa using Route.RootResult.blocks post₁
      refine (Amt.steps (k1 := 1) (K := 0) (exhaust_jump hc pu) le_rfl le_rfl (Amt.pure ?_)).mono
        (by unfold Route.fillCost at le₁; unfold tryBudget; omega) (fun _ _ _ _ _ g => g)
      exact ⟨w1, by omega, Or.inl ⟨rfl, rfl⟩⟩
    | true =>
      have res := post₁.2.2
      simp only [if_true] at res ⊢
      obtain ⟨hfee₁, hadv, wait⟩ := res
      have remStep := rem_step live.even wait.live.even hfee₁
      dsimp only at remStep
      have step_enter := offer_enter hc wait.pc
      have upOk := upOK_parentF gd hcr
      have offRun := wait.offers rd.code 0xa398 env₁ rfl upOk fix₁ off₁ sk₁ nz hn hj
      change Amt im ((u₁.setReg .x3 0xa398).setPC rootPC)
        (offP ctx (accU (skipOK 0) 0 cr) (u + 3) b.l b.r b.q n j)
        (43 + 58 * b.q.length + 13800 * (j + 1))
        (RootPost (parentF gd cr) 0xf90000 ((plan u).entry (2 + b.s % 2)) n j b
          ((u₁.setReg .x3 0xa398).setPC rootPC)) at offRun
      have qshort := wait.short
      have hrem_bound : fee₁ ≤ Route.remaining (u + 2) l h.l + Route.remaining (u + 2) r h.r + 32 :=
        by omega
      refine (Amt.steps (k1 := 2) (K := tryBudget u l r (f + 1) n j h - fee₁ - 2)
        step_enter le_rfl le_rfl ?_).mono
        (by unfold tryBudget; omega) (fun _ _ _ _ _ g => g)
      refine Amt.bind offRun (by unfold tryBudget; omega) ?_
      rintro t₁ y κ m₁ hκ ⟨regs, mem₁, ml, H⟩
      have link : t₁.getReg .x3 = 0xa398 := regs .x3 (by decide)
      have mem_u1 : MemEqOutside (rootRange 0xf90000) u₁ t₁ := mem₁
      have w2 : MemEqOutside searchWrites s t₁ := w1.trans (root_writes mem_u1)
      have blkB : blocks₁ + Route.amount ftsWeight (u + 3) h ≤
          (Tr.join m n₀ l r).lazyHard ftsWeight (u + 3) := by
        simpa using Route.RootResult.blocks post₁
      rcases y with (_ | ⟨p, ans⟩) | ⟨n', j'⟩
      · obtain ⟨pc₁, bill⟩ := H
        have stLost : Steps im t₁ 3 3 (t₁.setPC 0xa3d0) :=
          (rd.lost t₁ pc₁ link).trans (lost_jump hc (s := t₁.setPC 0xa38c) rfl)
        refine (Amt.steps (k1 := 3) (K := 0) stLost le_rfl le_rfl (Amt.pure ?_)).mono
          (by unfold tryBudget; omega) (fun _ _ _ _ _ g => g)
        exact ⟨w2, by omega, Or.inl ⟨rfl, rfl⟩⟩
      · obtain ⟨pc₁, bill, hp, base, ubase, dest, ⟨e, yIdx, eqp, fixed, ptr⟩, ds, dec, _, digs⟩ := H
        have valid := wait.valid p hp
        have hy : yIdx < 65536 := by
          have sl := wait.left.short
          have sr := wait.right.short
          rw [eqp, prU] at valid
          split at valid <;> simp only at valid <;> omega
        obtain ⟨t₂, n₂, hn₂, stHit, pc₂, xl, xr, gr, mr⟩ :=
          hit_exit hc rd pc₁ link base ptr hy ubase fixed dest
        have mem_u1' : MemEqOutside (rootRange 0xf90000) u₁ t₂ :=
          fun a ha => (mr a).trans (mem_u1 a ha)
        have w3 : MemEqOutside searchWrites s t₂ := fun a ha => (mr a).trans (w2 a ha)
        have sp₂ : t₂.getReg .x2 = 0xf90000 :=
          (gr .x2 (by decide)).trans ((regs .x2 (by decide)).trans (env₁.args 0 (by decide)).sp)
        have desc₂ : Descriptors u t₂ := root_desc env₁.lo env₁.hi env₁.desc mem_u1'
        have kids₂ := root_children env₁.lo env₁.hi shape wait.live mem_u1'
        have cand : Candidate u t₂ b.l b.r p.1 p.2 :=
          ⟨pc₂, sp₂, desc₂, ⟨m, n₀, l, r, eq, kids₂.1, kids₂.2,
            wait.live.even.2.2.2.1, wait.live.even.2.2.2.2,
            wait.live.refs.2.2.1, wait.live.refs.2.2.2⟩,
            valid.1, valid.2, by rw [eqp]; exact xl, by rw [eqp]; exact xr⟩
        have digs₂ : WDigs t₂ ((decodeHWotsTarget 0 cr ans).getD []) (htL 0) := by
          change decodeHWotsTarget 0 cr ans = some ds at dec
          rw [dec, Option.getD_some]
          exact fun i hi => (mr _).trans (digs i hi)
        refine (Amt.steps (k1 := n₂ + 3) (K := 0) stHit (by omega) le_rfl (Amt.pure ?_)).mono
          (by unfold tryBudget; omega) (fun _ _ _ _ _ g => g)
        exact ⟨w3, by omega, Or.inr ⟨b.l, b.r, p.1, p.2, ans, cand, rfl, digs₂⟩⟩
      · obtain ⟨pc₁, v8, v9, v23, vq, vn, vj, n1, n2, _, j2, bill⟩ := H
        have stMore : Steps im t₁ 2 2 (t₁.setPC 0x9edc) :=
          (rd.more t₁ pc₁ link).trans (more_jump hc (s := t₁.setPC 0xa14c) rfl)
        let t₂ := t₁.setPC 0x9edc
        have regs_ch : RegsPreserved Retry.changed u₁ t₂ := by
          intro r hr
          refine (regs r (fun hr' => hr (by simp [Retry.changed, hr']))).trans ?_
          cases r <;> first | rfl | exact False.elim (hr (by decide))
        have mem_u1₂ : MemEqOutside (rootRange 0xf90000) u₁ t₂ := mem_u1
        have env₂ := Route.restart_env env₁ regs_ch v23 mem_u1₂
        have here₂ : Here t₂ 1 :=
          ⟨v8, v9, (regs .x18 (by decide)).trans wait.here.base⟩
        have live₂ := wait.restart env₁.lo env₁.hi shape mem_u1₂ vq
        have fix₂ := root_offerFix mem_u1₂ fix₁
        have rec' := ih env₂ rfl here₂ live₂ rfl fix₂ vn vj n1 (by omega) (by omega)
          (by change l.cap + r.cap < f + b.s; omega)
        refine (Amt.steps (k1 := 2) (K := tryBudget u l r f n' j' {b with q := []})
          stMore le_rfl le_rfl ?_).mono
          (by unfold tryBudget; dsimp only; omega) (fun _ _ _ _ _ g => g)
        refine rec'.mono le_rfl ?_
        rintro out z cost' m₂ _ ⟨frame', blks', exit'⟩
        refine ⟨w2.trans frame', ?_, exit'⟩
        change m₂ + Route.amount ftsWeight (u + 3) b ≤ _ at blks'
        omega

private theorem fts_shape_spec {u : Nat} (hu : 4 ≤ u) (hv : u ≤ 6) :
    ∃ m l r, ftsShape u = .join m (mTop 4) l r ∧
      l.cap = 9559 ∧ r.cap = 9559 ∧ Wk.listBudget u ≤ 44415636 := by
  interval_cases u
  · exact ⟨mMod 4 1, _, _, rfl, rfl, rfl, by decide⟩
  · exact ⟨mMod 4 1, _, _, rfl, rfl, rfl, by decide⟩
  · exact ⟨mMod 4 1, _, _, rfl, rfl, rfl, by decide⟩

end RvsSearch

theorem search_run {im : Image} (hc : CodeAt im 0xa11c searchCode) : SearchSpec im := by
  intro rd hw hr hb gd o s cr ready hcr fix hcnt hskip
  have env := ready.env
  obtain ⟨m, l, r, eq, lcap, rcap, hbud⟩ := RvsSearch.fts_shape_spec env.lo env.hi
  have shape : Guard.Describes gd.pos.uLog 0 (.join m (mTop 4) l r) := by
    rw [← eq]; exact Guard.describes_fts env.lo
  have live₀ : Route.Live gd.pos.uLog m (mTop 4) l r 1 [] s (Route.initial l r) := by
    have tree := ready.tree
    rw [eq] at tree
    exact ⟨Route.StateAt.initial tree, Z.even_init (.join m (mTop 4) l r),
      indexed_init (.join m (mTop 4) l r)⟩
  have run := RvsSearch.try_run hc rd hw hr hb eq shape hcr (l.cap + r.cap + 1)
    env ready.pc ready.here live₀ rfl fix hcnt hskip (by decide) (by decide) (by decide)
    (by simp [Route.initial])
  dsimp only at run
  unfold query fullUP
  dsimp only
  rw [eq]
  have room := Route.room_first env.lo env.hi eq
  have init_rem : Route.remaining (gd.pos.uLog + 2) l (PSt.init l) +
      Route.remaining (gd.pos.uLog + 2) r (PSt.init r) + 272 =
      Route.fillCost gd.pos.uLog l r (Route.initial l r) := rfl
  have init_amt : Route.amount ftsWeight (gd.pos.uLog + 3) (Route.initial l r) = 0 := by
    simp [Route.amount, Route.initial, Route.paid_init]
  have hK : RvsSearch.tryBudget gd.pos.uLog l r (l.cap + r.cap + 1) (mTop 4) SKIP_K
      (Route.initial l r) + 130 * ((ftsShape gd.pos.uLog).lazyHard ftsWeight (gd.pos.uLog + 3) +
        mTop 4) + SFit.sortBelow false (ftsShape gd.pos.uLog) ≤ 300000000 := by
    simp only [RvsSearch.tryBudget, Route.initial]
    rw [lcap, rcap] at *
    have : mTop 4 = 1129759 := rfl
    have : SKIP_K = 13 := rfl
    omega
  refine SimRun.conseq run (by omega) ?_
  rintro t z c ⟨k, hk, _, hcyc, frame, blks, exit⟩ _
  rw [init_amt, Nat.add_zero, ← eq] at blks
  rw [← eq]
  unfold ORACLE_QUERY_RISCV_CYCLES at hcyc
  refine ⟨by omega, frame, exit⟩

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
