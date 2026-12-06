import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTree
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunOwnerSlot
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunRowEnd
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunOutputs

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunRows

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunSelection
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLevels (depth_le prefix_nat prefix_bounds)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLevelSetup (guard)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTree (Prefixes prefix_frame)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsOwner (owner ownerCost OwnerResult)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRows (owners rows RowResult rowCost)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunQueries (hashFrame)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMem (widen_frame no_stores slot_frame)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunReturn (savedReg)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)

open private ownerRow ownerAt from ShrincsGolfCandidate.F139_2846.Machine.SignBgsRows

set_option maxRecDepth 22000
set_option maxHeartbeats 2500000
set_option maxErrors 8

abbrev rowFrame (r : Fin 12) : List (Nat × Nat) :=
  SignBgsRunTree.frame r True ++ [(rowBase r.val, rowBase r.val + 6144)]

abbrev frame : List (Nat × Nat) :=
  SignBgsRunTree.scratch ++ [(0x2000, 0x2498), (0x5000, 0x8000)]

structure Data (s : MachineState) (seed : Node) (d : HMsgDecoded) : Prop where
  seed0 : s.getMem 0#64 = seed.1
  seed1 : s.getMem 8#64 = seed.2
  rodata : RodataAt signImage s
  decoded : SignDecodeHMsgFields.At s d

theorem data_frame {s t : MachineState} {seed : Node} {d : HMsgDecoded}
    (hs : Data s seed d) (hm : ∀ a : Word, a.toNat < 0x1000 ∨ 0xfff650 ≤ a.toNat → t.getMem a = s.getMem a) :
    Data t seed d := by
  have hb (a : Word) (ha : 0xfff650 ≤ (alignToDword a).toNat) : t.getByte a = s.getByte a := by
    unfold MachineState.getByte
    rw [hm _ (.inr ha)]
  refine ⟨(hm _ (by decide)).trans hs.seed0, (hm _ (by decide)).trans hs.seed1, ?_,
    (hm _ (by decide)).trans hs.decoded.pos, ?_, ?_⟩
  · intro i hi
    change i < signRodataBytes.length at hi
    rw [signRodataBytes_length] at hi
    rw [hb]
    · exact hs.rodata i hi
    · rw [dataBase_sign, alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]
      omega
  · intro j
    rw [hb _ (by fin_cases j <;> decide)]
    exact hs.decoded.initialOwner j
  · intro r
    refine ⟨(hb _ (by fin_cases r <;> decide)).trans (hs.decoded.round r).owner,
      (hb _ (by fin_cases r <;> decide)).trans (hs.decoded.round r).leaf, ?_⟩
    intro j hj
    have hj' : j < 5 := by
      have hh := width_eq r
      have hw : width r.val ≤ 5 := by fin_cases r <;> decide
      omega
    exact (hb _ (by fin_cases r <;> interval_cases j <;> decide)).trans ((hs.decoded.round r).values j hj)

theorem owner_nat (r o : Nat) (ho : o ≤ 256) : (ownerSlot r o).toNat = rowBase r + 24 * o := by
  apply bv_ofNat_toNat_of_lt
  unfold rowBase
  omega

private theorem owners_le (r : Nat) : owners r ≤ 256 := by unfold owners; split <;> decide

private theorem prefix_end (r : Fin 12) :
    (prefixSlot r (rowDepth r.val + guard r)).toNat ≤ 0x2498 := by fin_cases r <;> decide

private theorem prefix_start (r : Fin 12) : 0x2000 ≤ (prefixSlot r 0).toNat := by fin_cases r <;> decide

private theorem prefix_disjoint (r q : Fin 12) (h : r.val < q.val) :
    (prefixSlot r (rowDepth r.val + guard r)).toNat ≤ (prefixSlot q 0).toNat := by
  fin_cases r <;> fin_cases q <;> first | exact False.elim ((by decide : ¬ _) h) | decide

structure Context (s : MachineState) (r : Fin 12) (next : Word) : Prop where
  stack : s.getReg .x2 = signStack
  digestReg : s.getReg .x8 = digest
  nextReg : s.getReg .x9 = next
  round : s.getReg .x18 = BitVec.ofNat 64 r.val
  answer : s.getReg .x21 = 0x1180#64
  parity : s.getReg .x22 = BitVec.ofNat 64 (r.val % 2)
  base : s.getReg .x26 = 0x5000#64
  wire : s.getReg .x27 = 0x2000#64

structure Begin (s : MachineState) (r : Fin 12) (next : Word) : Prop where
  pc : s.pc = 0x1ae4#64
  ctx : Context s r next
  count : s.getReg .x23 = BitVec.ofNat 64 (owners r.val)

structure Cursor (s : MachineState) (r : Fin 12) (i : Nat) (next : Word) : Prop where
  pc : s.pc = if i < owners r.val then 0x1b34#64 else 0x1b7c#64
  ctx : Context s r next
  count : s.getReg .x23 = BitVec.ofNat 64 (owners r.val - i)
  owner : s.getReg .x19 = BitVec.ofNat 64 i
  saved : s.getReg .x20 = prefixSlot r 0
  current : s.getReg .x24 = ownerSlot r.val 0
  write : s.getReg .x25 = ownerSlot r.val i

abbrev iterFrame (r : Fin 12) (i : Nat) (track : Prop) [Decidable track] : List (Nat × Nat) :=
  SignBgsRunTree.frame r track ++ [((ownerSlot r.val i).toNat, (ownerSlot r.val i).toNat + 24)]

private theorem widen_iter {s t : MachineState} {r : Fin 12} {i ow : Nat} (hi : i < owners r.val)
    (hm : MemEqOutside (iterFrame r i (i = ow)) s t) : MemEqOutside (rowFrame r) s t := by
  have hh := owners_le r.val
  apply widen_frame hm
  intro rg hrg
  simp only [iterFrame, SignBgsRunTree.frame, List.mem_append, List.mem_singleton] at hrg
  rcases hrg with (hm | hm) | rfl
  · refine ⟨rg, ?_, le_rfl, le_rfl⟩
    simp only [rowFrame, SignBgsRunTree.frame, List.mem_append, List.mem_singleton]
    exact .inl (.inl hm)
  · by_cases h : i = ow
    · have hmem : rg ∈ SignBgsRunTree.prefixFrame r True := by
        simpa [SignBgsRunTree.prefixFrame, h] using hm
      exact ⟨rg, by simp only [rowFrame, SignBgsRunTree.frame, List.mem_append]; exact .inl (.inr hmem),
        le_rfl, le_rfl⟩
    · simp [SignBgsRunTree.prefixFrame, h] at hm
  · refine ⟨(rowBase r.val, rowBase r.val + 6144), by simp [rowFrame], ?_, ?_⟩ <;>
      simp only [Prod.fst, Prod.snd, owner_nat r.val i (by omega)] <;> omega

private theorem row_wide {s t : MachineState} {r : Fin 12}
    (hm : MemEqOutside (rowFrame r) s t) : MemEqOutside frame s t := by
  apply widen_frame hm
  intro rg hrg
  simp only [rowFrame, SignBgsRunTree.frame, SignBgsRunTree.prefixFrame, if_true,
    List.mem_append, List.mem_singleton] at hrg
  rcases hrg with (hrg | rfl) | rfl
  · have hs : rg ∈ SignBgsRunTree.scratch := by
      simpa only [SignBgsRunTree.scratch, SignBgsRunTree.treeScratch, List.mem_append, List.mem_singleton] using hrg
    exact ⟨rg, List.mem_append_left _ hs, le_rfl, le_rfl⟩
  · exact ⟨(0x2000, 0x2498), by simp [frame], prefix_start r, prefix_end r⟩
  · exact ⟨(0x5000, 0x8000), by simp [frame], by unfold rowBase; omega, by unfold rowBase; omega⟩

theorem keep_data {s t : MachineState} {seed : Node} {d : HMsgDecoded}
    (hs : Data s seed d) (hm : MemEqOutside frame s t) : Data t seed d := by
  apply data_frame hs
  intro a ha
  apply hm
  simp only [frame, SignBgsRunTree.scratch, SignBgsRunTree.treeScratch, hashFrame, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
  rintro rg (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp only [Prod.fst, Prod.snd] <;> omega

private theorem iter (s : MachineState) (r : Fin 12) (i : Nat) (seed : Node) (d : HMsgDecoded)
    (next : Word) (child : Nat → NodeC) (hi : i < owners r.val) (hs : Cursor s r i next) (hd : Data s seed d)
    (hx : ∀ j < 2 ^ rowDepth r.val, if next = 0#64 then child j = zeroNodeC else
      let q := (next + BitVec.ofNat 64 (384 * (i % 16))) + BitVec.ofNat 64 (24 * j)
      SlotValid q ∧ 0x5000 ≤ q.toNat ∧ q.toNat + 24 ≤ 0x8000 ∧ SlotAt s q (child j)) :
    let sel := selection d
    SimRun signImage s (owner seed (BitVec.ofNat 64 d.pos.val) r.val i
      (sel.leaf r.val) (sel.digit r.val) (i == sel.owner r.val) child) 56018
      (fun t x c => Cursor t r (i + 1) next ∧ SlotAt t (ownerSlot r.val i) x.root ∧
        (i = sel.owner r.val → Prefixes t r x) ∧ MemEqOutside (iterFrame r i (i = sel.owner r.val)) s t ∧
        c.cycles ≤ 202000 ∧ c.blocks = ownerCost r.val ∧ c.calls = ownerCost r.val) := by
  let sel := selection d
  let u := treeCall.res.toState s
  obtain ⟨hc, hpc, hra, hsp, h10, h11, h12, h13, h14, h15, hm⟩ :=
    call_tree s (hs.pc.trans (if_pos hi)) hs.ctx.stack
  have hdata := data_frame hd (fun a _ => hm a)
  have hx' (j : Nat) (hj : j < 2 ^ rowDepth r.val) :
      if next = 0#64 then child j = zeroNodeC else
        let q := (next + BitVec.ofNat 64 (384 * (i % 16))) + BitVec.ofNat 64 (24 * j)
        SlotValid q ∧ 0x5000 ≤ q.toNat ∧ q.toNat + 24 ≤ 0x8000 ∧ SlotAt u q (child j) := by
    have h := hx j hj
    by_cases hz : next = 0#64
    · simpa only [if_pos hz] using h
    · simp only [if_neg hz] at h ⊢
      exact ⟨h.1, h.2.1, h.2.2.1, slot_frame h.1 h.2.2.2 (no_stores hm []) (by simp)⟩
  have hcall := SignBgsRunTree.run u r i d seed next child hi hpc hsp
    (by rw [hra]; decide) h10 (h11.trans hs.ctx.round) (h12.trans hs.owner)
    (h13.trans hs.ctx.digestReg) (h14.trans hs.ctx.nextReg) (h15.trans hs.saved)
    hdata.seed0 hdata.seed1 hdata.rodata hdata.decoded hx'
  refine (SimRun.steps_then hc hcall).then_steps_var (M := 10) ?_
  rintro v x c ⟨ct, ⟨hv, hvsp, hvRegs, hroot, hprefix, hmem, hcy, hb, ha⟩, _, rfl⟩ _
  have hReg (j : Fin 13) (hj : j.val ≠ 0) : v.getReg (savedReg j) = s.getReg (savedReg j) := by
    refine (hvRegs j).trans ?_
    fin_cases j <;> first | rfl | exact False.elim (hj rfl)
  have hbound := owners_le r.val
  let rem := owners r.val - (i + 1)
  have hrem : owners r.val - i = rem + 1 := by dsimp [rem]; omega
  obtain ⟨hstore, htPc, htSlot, htPtr, htOwner, htRem, htRegs, htMem⟩ :=
    SignBgsRunOwnerSlot.store_owner v (ownerSlot r.val i) x.root i rem (hv.trans hra) hvsp
      ((hReg 10 (by decide)).trans hs.write) (ownerSlot_valid r.val i hi) hroot ((hReg 4 (by decide)).trans hs.owner)
      ((hReg 8 (by decide)).trans (hs.count.trans (congrArg (BitVec.ofNat 64) hrem))) (by omega) (by dsimp [rem]; omega)
  let t := SignBgsRunOwnerSlot.storeBlock.res.toState v
  have htR (j : Fin 13) (hj : j.val ≠ 0) (hn : savedReg j ∉ SignBgsRunOwnerSlot.storeClobbers) :
      t.getReg (savedReg j) = s.getReg (savedReg j) := (htRegs _ hn).trans (hReg j hj)
  have hcur : Cursor t r (i + 1) next := by
    refine ⟨?_, ⟨(htRegs .x2 (by decide)).trans hvsp, (htR 1 (by decide) (by decide)).trans hs.ctx.digestReg,
      (htR 2 (by decide) (by decide)).trans hs.ctx.nextReg, (htR 3 (by decide) (by decide)).trans hs.ctx.round,
      (htR 6 (by decide) (by decide)).trans hs.ctx.answer, (htR 7 (by decide) (by decide)).trans hs.ctx.parity,
      (htR 11 (by decide) (by decide)).trans hs.ctx.base, (htR 12 (by decide) (by decide)).trans hs.ctx.wire⟩,
      htRem, htOwner, (htR 5 (by decide) (by decide)).trans hs.saved, (htR 9 (by decide) (by decide)).trans hs.current, ?_⟩
    · by_cases h : i + 1 < owners r.val
      · rw [if_pos h, htPc, if_neg (by dsimp [rem]; omega)]
      · rw [if_neg h, htPc, if_pos (by dsimp [rem]; omega)]
    · rw [htPtr]
      unfold ownerSlot
      rw [bv_ofNat_add]
      congr 1
  refine ⟨10, 10, t, le_rfl, hstore, hcur, htSlot, ?_,
    ((no_stores hm _).trans hmem).append htMem, ?_, ?_, ?_⟩
  · intro he
    apply prefix_frame (hprefix he) htMem
    intro j hj
    obtain ⟨_, _, hh⟩ := prefix_bounds r j hj
    simp only [List.mem_singleton, forall_eq, owner_nat r.val i (by omega), Prod.fst]
    unfold rowBase
    omega
  · dsimp [ExecCost.add]; omega
  · simpa [ExecCost.add] using hb
  · simpa [ExecCost.add] using ha


private theorem child_addr (r i j : Nat) :
    (ownerSlot (r + 1) 0 + BitVec.ofNat 64 (384 * (i % 16))) + BitVec.ofNat 64 (24 * j) =
      ownerSlot (r + 1) ((i % 16) * 16 + j) := by
  unfold ownerSlot
  rw [bv_ofNat_add, bv_ofNat_add]
  congr 1
  omega

private theorem slot_in_row {r i : Nat} (hi : i < owners r) :
    SlotValid (ownerSlot r i) ∧ 0x5000 ≤ (ownerSlot r i).toNat ∧
      (ownerSlot r i).toNat + 24 ≤ 0x8000 := by
  have hh := owners_le r
  refine ⟨ownerSlot_valid r i hi, ?_⟩
  rw [owner_nat _ _ (by omega)]
  unfold rowBase
  omega

private theorem keep_child {s t : MachineState} {r : Fin 12} {i : Nat} {x : NodeC}
    (hi : i < owners (r.val + 1)) (hx : SlotAt s (ownerSlot (r.val + 1) i) x)
    (hm : MemEqOutside (rowFrame r) s t) : SlotAt t (ownerSlot (r.val + 1) i) x := by
  obtain ⟨hp, hlo, hhi⟩ := slot_in_row hi
  apply slot_frame hp hx hm
  intro rg hrg
  simp only [rowFrame, SignBgsRunTree.frame, SignBgsRunTree.scratch, SignBgsRunTree.treeScratch,
    SignBgsRunTree.prefixFrame, hashFrame, if_true, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hrg
  have hend := prefix_end r
  have hb := owners_le (r.val + 1)
  rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Prod.fst, Prod.snd] <;> try omega
  rw [owner_nat (r.val + 1) i (by omega)]
  unfold rowBase
  omega

private theorem keep_earlier {s t : MachineState} {r : Fin 12} {i j ow : Nat} {x : OwnerResult r.val}
    (hi : i < owners r.val) (hj : j < i) (hx : SlotAt s (ownerSlot r.val j) x.root ∧
      (j = ow → Prefixes s r x)) (hm : MemEqOutside (iterFrame r i (i = ow)) s t) :
    SlotAt t (ownerSlot r.val j) x.root ∧ (j = ow → Prefixes t r x) := by
  have hh := owners_le r.val
  obtain ⟨hp, hlo, hhi⟩ := slot_in_row (r := r.val) (i := j) (by omega)
  refine ⟨slot_frame hp hx.1 hm ?_, ?_⟩
  · intro rg hrg
    by_cases he : i = ow <;>
      simp only [iterFrame, SignBgsRunTree.frame, SignBgsRunTree.scratch, SignBgsRunTree.treeScratch,
        SignBgsRunTree.prefixFrame, hashFrame, he, if_true, if_false, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hrg <;>
      (rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Prod.fst, Prod.snd] <;>
        first | omega | (have := prefix_end r; omega) |
          (rw [owner_nat _ j (by omega), owner_nat _ i (by omega)]; omega) |
          (rw [← he, owner_nat _ j (by omega), owner_nat _ i (by omega)]; omega))
  · intro he
    have hn : i ≠ ow := by omega
    apply prefix_frame (hx.2 he) hm
    intro k hk rg hrg
    obtain ⟨_, hl, hh⟩ := prefix_bounds r k hk
    simp only [iterFrame, SignBgsRunTree.frame, SignBgsRunTree.scratch, SignBgsRunTree.treeScratch,
      SignBgsRunTree.prefixFrame, hashFrame, if_neg hn, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hrg
    rcases hrg with rfl | rfl | rfl | rfl | rfl <;> simp only [Prod.fst, Prod.snd] <;>
      first | omega | (rw [owner_nat _ _ (by omega)]; unfold rowBase; omega)

structure After (s : MachineState) (r : Fin 12) : Prop where
  pc : s.pc = if r.val = 0 then 0x1b88#64 else 0x1ae4#64
  stack : s.getReg .x2 = signStack
  digestReg : s.getReg .x8 = digest
  nextReg : s.getReg .x9 = ownerSlot r.val 0
  answer : s.getReg .x21 = 0x1180#64
  base : s.getReg .x26 = 0x5000#64
  wire : s.getReg .x27 = 0x2000#64
  nextRow : r.val ≠ 0 → s.getReg .x18 = BitVec.ofNat 64 (r.val - 1) ∧
    s.getReg .x22 = BitVec.ofNat 64 ((r.val - 1) % 2) ∧
    s.getReg .x23 = BitVec.ofNat 64 (owners (r.val - 1))

theorem run_row (s : MachineState) (r : Fin 12) (d : HMsgDecoded) (seed : Node)
    (next : Word) (child : Nat → Nat → NodeC) (hs : Begin s r next) (hd : Data s seed d)
    (hn : next = 0#64 ∨ next = ownerSlot (r.val + 1) 0)
    (hx : ∀ i < owners r.val, ∀ j < 2 ^ rowDepth r.val, if next = 0#64 then child i j = zeroNodeC
      else SlotAt s (ownerSlot (r.val + 1) ((i % 16) * 16 + j)) (child i j)) :
    SimRun signImage s (ownerRow seed (BitVec.ofNat 64 d.pos.val) (selection d) r.val child)
      (20 + owners r.val * 56018 + 7)
      (fun t xs c => After t r ∧ (∀ j, SlotAt t (ownerSlot r.val j.val) (xs j).root) ∧
        Prefixes t r (ownerAt xs ((selection d).owner r.val)) ∧ MemEqOutside (rowFrame r) s t ∧
        c.cycles ≤ 33 + owners r.val * 202000 ∧
        c.blocks = owners r.val * ownerCost r.val ∧ c.calls = owners r.val * ownerCost r.val) := by
  obtain ⟨u, hstart, hupc, hu19, hu20, hu24, hu25, huR, huM⟩ :=
    SignBgsRunRowStart.start_row s r hs.pc hs.ctx.round hs.ctx.parity hs.count hs.ctx.answer
      hs.ctx.base hs.ctx.wire hd.rodata
  let sel := selection d
  let ow := sel.owner r.val
  let n := owners r.val
  have hown : ow < n := owner_lt d r
  have hcur : Cursor u r 0 next :=
    ⟨hupc.trans (if_pos (by omega)).symm,
      ⟨(huR _ (by decide)).trans hs.ctx.stack, (huR _ (by decide)).trans hs.ctx.digestReg,
        (huR _ (by decide)).trans hs.ctx.nextReg, (huR _ (by decide)).trans hs.ctx.round,
        (huR _ (by decide)).trans hs.ctx.answer, (huR _ (by decide)).trans hs.ctx.parity,
        (huR _ (by decide)).trans hs.ctx.base, (huR _ (by decide)).trans hs.ctx.wire⟩,
      (huR _ (by decide)).trans hs.count, hu19, hu20, hu24, hu25⟩
  let C (i : Nat) (t : MachineState) := Cursor t r i next ∧ MemEqOutside (rowFrame r) s t
  let W (i : Nat) (t : MachineState) (x : OwnerResult r.val) :=
    SlotAt t (ownerSlot r.val i) x.root ∧ (i = ow → Prefixes t r x)
  unfold ownerRow
  refine (SimRun.steps_then hstart
    (SignBgsRunLoop.run_row signImage _ C W (rowFrame r) n 56018 202000 (ownerCost r.val)
      ?_ n 0 u (by simp) ⟨hcur, no_stores huM _⟩)).then_steps_var (M := 7) ?_
  · intro i hi v hv
    have hbound : 2 ^ rowDepth r.val ≤ 16 := by fin_cases r <;> decide
    have howners : owners (r.val + 1) = 256 := by unfold owners; rw [if_neg (by omega)]
    have hvx (j : Nat) (hj : j < 2 ^ rowDepth r.val) :
        if next = 0#64 then child i j = zeroNodeC else
          let q := (next + BitVec.ofNat 64 (384 * (i % 16))) + BitVec.ofNat 64 (24 * j)
          SlotValid q ∧ 0x5000 ≤ q.toNat ∧ q.toNat + 24 ≤ 0x8000 ∧ SlotAt v q (child i j) := by
      have hh := hx i hi j hj
      by_cases hz : next = 0#64
      · simpa only [if_pos hz] using hh
      · simp only [if_neg hz] at hh ⊢
        have hnext := hn.resolve_left hz
        rw [hnext, child_addr]
        have hj' : i % 16 * 16 + j < owners (r.val + 1) := by
          have := Nat.mod_lt i (by decide : 0 < 16)
          omega
        obtain ⟨hp, hlo, hhi⟩ := slot_in_row hj'
        exact ⟨hp, hlo, hhi, keep_child hj' hh hv.2⟩
    refine (iter v r i seed d next (child i) hi hv.1 (keep_data hd (row_wide hv.2)) hvx).conseq le_rfl ?_
    rintro t x c ⟨ht, htSlot, htPrefixes, hm, hc, hb, ha⟩ _
    have hf := widen_iter hi hm
    exact ⟨⟨ht, hv.2.trans hf⟩, ⟨htSlot, htPrefixes⟩, hf,
      fun j hj _ hx => keep_earlier hi hj hx hm, hc, hb, ha⟩
  · rintro v xs c ⟨ct, ⟨⟨hv, hvMem⟩, hslots, _, _, hcy, hb, ha⟩, _, rfl⟩ _
    simp only [Nat.zero_add] at hv hslots
    obtain ⟨t, k, hk, hkBound, htpc, hnext, hrow, htR, htM⟩ :=
      SignBgsRunRowEnd.finish_row v r (hv.pc.trans (if_neg (Nat.lt_irrefl _)))
        hv.ctx.round hv.ctx.parity hv.current
    have hmem := no_stores htM []
    refine ⟨k, k, t, hkBound, hk, ⟨htpc, (htR _ (by decide)).trans hv.ctx.stack,
      (htR _ (by decide)).trans hv.ctx.digestReg, hnext, (htR _ (by decide)).trans hv.ctx.answer,
      (htR _ (by decide)).trans hv.ctx.base, (htR _ (by decide)).trans hv.ctx.wire, hrow⟩,
      ?_, ?_, hvMem.trans (no_stores htM _), ?_, ?_, ?_⟩
    · intro j
      exact slot_frame (ownerSlot_valid _ _ j.isLt) (hslots j).1 hmem (by simp)
    · have hindex : (⟨ow % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨ow, hown⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hown)
      change Prefixes t r (xs ⟨ow % n, _⟩)
      rw [hindex]
      exact prefix_frame ((hslots ⟨ow, hown⟩).2 rfl) hmem (by simp)
    · dsimp [ExecCost.add]; omega
    · simpa [ExecCost.add] using hb
    · simpa [ExecCost.add] using ha

def roundOf (k : Nat) : Fin 12 := ⟨11 - k, by omega⟩

private theorem keep_prefix {s t : MachineState} {r q : Fin 12} {x : OwnerResult q.val}
    (hr : r.val < q.val) (hx : Prefixes s q x) (hm : MemEqOutside (rowFrame r) s t) :
    Prefixes t q x := by
  apply prefix_frame hx hm
  intro j hj rg hrg
  obtain ⟨_, hlo, hhi⟩ := prefix_bounds q j hj
  have hdis := prefix_disjoint r q hr
  have hw : rowDepth q.val + guard q ≤ 5 := by fin_cases q <;> decide
  simp only [rowFrame, SignBgsRunTree.frame, SignBgsRunTree.scratch, SignBgsRunTree.treeScratch,
    SignBgsRunTree.prefixFrame, hashFrame, if_true, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hrg
  rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Prod.fst, Prod.snd] <;>
    try (first | omega | (unfold rowBase; omega))
  rw [prefix_nat q 0 (by decide)] at hdis
  rw [prefix_nat q j (by omega)]
  omega

def RowsPost (s : MachineState) (d : HMsgDecoded) (k : Nat)
    (t : MachineState) (x : RowResult k) (c : ExecCost) : Prop :=
  let r := roundOf k
  After t r ∧ (∀ j, SlotAt t (ownerSlot r.val j.val) (x.entries j).root) ∧
  Prefixes t r (ownerAt x.entries ((selection d).owner r.val)) ∧
  (∀ q : Fin 12, ∀ v, x.previous q.val = some v → r.val < q.val ∧ Prefixes t q v) ∧
  MemEqOutside frame s t ∧ c.cycles ≤ (k + 1) * 52000000 ∧
  c.blocks = rowCost k ∧ c.calls = rowCost k

theorem run (s : MachineState) (seed : Node) (d : HMsgDecoded) (k : Nat) (hk : k ≤ 11)
    (hs : Begin s 11 0#64) (hd : Data s seed d) :
    SimRun signImage s (rows seed (BitVec.ofNat 64 d.pos.val) (selection d) k)
      ((k + 1) * 14340635) (RowsPost s d k) := by
  let ta := BitVec.ofNat 64 d.pos.val
  let sel := selection d
  induction k with
  | zero =>
    unfold rows
    have hrow := run_row s (11 : Fin 12) d seed 0#64 (fun _ _ => zeroNodeC) hs hd (.inl rfl)
      (fun _ _ _ _ => by simp)
    change SimRun signImage s (ownerRow seed ta sel 11 (fun _ _ => zeroNodeC) >>=
      pure ∘ (fun xs => (⟨xs, fun _ => none⟩ : RowResult 0))) 14340635 _
    rw [← map_eq_bind_pure_comp]
    refine (hrow.map (fun xs => (⟨xs, fun _ => none⟩ : RowResult 0))).conseq (by decide) ?_
    rintro t x c ⟨xs, ⟨ht, hs, hpr, hm, hc, hb, ha⟩, rfl⟩ _
    exact ⟨ht, hs, hpr, (by intro q v h; cases h), row_wide hm,
      hc.trans (by decide : 33 + owners 11 * 202000 ≤ 52000000), hb, ha⟩
  | succ k ih =>
    let r := roundOf (k + 1)
    let q := roundOf k
    have hrq : r.val + 1 = q.val := by dsimp [r, q, roundOf]; omega
    have hqr : q.val ≠ 0 := by omega
    unfold rows
    rw [show (k + 1 + 1) * 14340635 = (k + 1) * 14340635 + 14340635 by omega]
    refine (ih (by omega)).bind_accumulate (m₂ := 14340635) ?_
    rintro u prev c₁ ⟨hu, hslots, hprefix, hprevious, hm, hc, hb, ha⟩ _
    obtain ⟨hur, hup, hun⟩ := hu.nextRow hqr
    have hEq : q.val - 1 = r.val := by omega
    have huStart : Begin u r (ownerSlot q.val 0) :=
      ⟨hu.pc.trans (if_neg hqr), ⟨hu.stack, hu.digestReg, hu.nextReg, hEq ▸ hur, hu.answer,
        hEq ▸ hup, hu.base, hu.wire⟩, hEq ▸ hun⟩
    let child (i j : Nat) := (ownerAt prev.entries ((i % 16) * 16 + j)).root
    have hchild (i : Nat) (hi : i < owners r.val) (j : Nat) (hj : j < 2 ^ rowDepth r.val) :
        if ownerSlot q.val 0 = 0#64 then child i j = zeroNodeC else
          SlotAt u (ownerSlot (r.val + 1) ((i % 16) * 16 + j)) (child i j) := by
      have hwidth : 2 ^ rowDepth r.val ≤ 16 := pow_le_pow_right₀ (by decide) (depth_le r)
      have howners : owners q.val = 256 := by unfold owners; rw [if_neg hqr]
      have hlt : i % 16 * 16 + j < owners q.val := by
        have := Nat.mod_lt i (by decide : 0 < 16)
        omega
      have hne : ownerSlot q.val 0 ≠ 0#64 := by
        intro he
        have h := congrArg BitVec.toNat he
        rw [owner_nat _ _ (by decide)] at h
        unfold rowBase at h
        change _ = 0 at h
        omega
      rw [if_neg hne, hrq]
      change SlotAt u (ownerSlot q.val ((i % 16) * 16 + j))
        (prev.entries ⟨((i % 16) * 16 + j) % owners q.val, _⟩).root
      simpa only [Nat.mod_eq_of_lt hlt] using hslots ⟨_, hlt⟩
    have hrow := run_row u r d seed (ownerSlot q.val 0) child huStart (keep_data hd hm)
      (.inr (by rw [hrq])) hchild
    let output (entries : Fin (owners r.val) → OwnerResult r.val) : RowResult (k + 1) :=
      ⟨entries, fun v => if hv : q.val = v then some (hv ▸ ownerAt prev.entries (sel.owner q.val))
        else prev.previous v⟩
    change SimRun signImage u (ownerRow seed ta sel r.val child >>= pure ∘ output) 14340635 _
    rw [← map_eq_bind_pure_comp]
    refine (hrow.map output).conseq (by have := owners_le r.val; omega) ?_
    rintro t x c₂ ⟨xs, ⟨ht, hslots', hprefix', hm₂, hc₂, hb₂, ha₂⟩, rfl⟩ _
    refine ⟨ht, hslots', hprefix', ?_, hm.trans (row_wide hm₂), ?_, ?_, ?_⟩
    · intro v x hx
      dsimp only [output] at hx
      by_cases he : q.val = v.val
      · have hv : q = v := Fin.ext he
        subst v
        simp only [dif_pos trivial, Option.some.injEq] at hx
        subst x
        exact ⟨by omega, keep_prefix (by omega) hprefix hm₂⟩
      · have hh := hprevious v x (by simpa only [dif_neg he] using hx)
        exact ⟨by omega, keep_prefix (by omega) hh.2 hm₂⟩
    · have := owners_le r.val
      dsimp [ExecCost.add]; omega
    · exact congrArg₂ Nat.add hb hb₂
    · exact congrArg₂ Nat.add ha ha₂

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunRows
