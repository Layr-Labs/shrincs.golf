-- Modified by ty-perbole. Prove the single shared path with two shallow flags and a running adjustment.
-- Modified by ty-perbole. Integrate Sikloon-btc PR 994 (9a7f6b94) path routes with the packed verifier startup.
-- Modified 2026-12-17 (Yukon, pad chain): a slot enters a chain of additions that falls into the core; the proof runs chain and core as one block and carries the chain base in x28.
-- Modified 2026-12-17 (Yukon, path links): a slot is one link; the proof carries the digit pointer and the bit offset of the core from slot to slot and follows the joining jumps of the shared route tails.
-- Modified 2026-12-16 by PiHiker. Prove the shared verifier path decoder.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.Slot
import ShrincsGolfCandidate.Match.Machine.Unpack

namespace ShrincsGolfCandidate.S2769.Machine.PathP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

abbrev wd (N P : Nat) : Word := BitVec.ofNat 64 (N / 2 ^ P)

def row (a b : Nat) : List Nat := (List.range (4 + (a + b))).map (ftsBits (4 + (a + b))) ++ (List.range 4).flatMap fun l =>
  (List.range (htHeight l - (if l = 1 then a else if l = 3 then b else 0) - 1 - if l = 3 then 1 else 0)).map fun j =>
    mBit l (if j + 1 = 1 then htHeight l - 1 else htHeight l - (if l = 1 then a else if l = 3 then b else 0) - (j + 1))

theorem sh_lt (l lf : Nat) : shallow l lf < 2 := by unfold shallow; split_ifs <;> decide

theorem slotBits_eq (p : HTPos) : slotBits p = row (shallow 1 p.lf1.val) (shallow 3 p.lf3.val) := by
  have h0 : shallow 0 p.lf0.val = 0 := if_neg (Nat.not_le.mpr p.lf0.isLt)
  have h2 : shallow 2 p.lf2.val = 0 := if_neg (Nat.not_le.mpr p.lf2.isLt)
  have e : ∀ l < 4, shallow l (p.leafAt l) = if l = 1 then shallow 1 p.lf1.val else if l = 3 then shallow 3 p.lf3.val else 0 := by
    intro l hl
    interval_cases l
    exacts [h0, rfl, h2, rfl]
  unfold slotBits row
  refine congrArg₂ _ rfl ?_
  refine List.flatMap_congr fun l hl => ?_
  have hl4 := List.mem_range.mp hl
  simp only [layLen, layBits, pathLen, e l hl4, Nat.succ_ne_zero, if_false]

def offs (a b j : Nat) : Nat := (((row a b).take j).map fun x => 120 - x).sum
theorem slotOff_eq (p : HTPos) (j : Nat) : slotOff p j = offs (shallow 1 p.lf1.val) (shallow 3 p.lf3.val) j := by rw [slotOff, slotBits_eq]; rfl

end ShrincsGolfCandidate.S2769.Machine.PathP

namespace ShrincsGolfCandidate.S2769.Machine.Survive
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8192

private def routeSlots (f : Fin 4) : List Nat :=
  ([[0, 1, 9, 10, 11, 13, 14, 15, 16, 17, 20, 23, 27, 29, 31, 32, 35, 37, 61, 62, 64, 39, 41, 42, 44, 46, 61, 62, 64, 48, 50, 52, 53, 54, 55, 56, 57],
    [0, 1, 4, 9, 10, 11, 13, 14, 15, 16, 17, 20, 23, 27, 29, 32, 35, 37, 61, 62, 64, 39, 41, 42, 44, 46, 61, 62, 64, 48, 50, 52, 53, 54, 55, 56, 57],
    [0, 1, 4, 9, 10, 11, 13, 14, 15, 16, 17, 20, 23, 27, 29, 31, 32, 35, 37, 61, 62, 64, 39, 41, 42, 44, 46, 61, 62, 64, 48, 50, 53, 54, 55, 56, 57],
    [0, 1, 4, 6, 9, 10, 11, 13, 14, 15, 16, 17, 20, 23, 27, 29, 32, 35, 37, 61, 62, 64, 39, 41, 42, 44, 46, 61, 62, 64, 48, 50, 53, 54, 55, 56, 57]] : List (List Nat)).getD f.val []

private def routeSlotAt (f : Fin 4) (i : Nat) : Nat := (routeSlots f).getD i 0

private def routeTraces (f : Fin 4) : List (List Nat) :=
  ([[[0], [1, 8], [9], [10], [11, 12], [13], [14], [15], [16], [17, 18, 19], [20, 22], [23, 24, 26], [27, 28], [29, 30], [31], [32, 33, 34], [35, 36], [37, 59, 60], [61], [62, 63], [64, 65, 38], [39, 40], [41], [42, 43], [44, 45], [46, 59, 60], [61], [62, 63], [64, 65, 47], [48, 49], [50, 51], [52], [53], [54], [55], [56]],
    [[0], [1, 2, 3], [4, 6, 7, 8], [9], [10], [11, 12], [13], [14], [15], [16], [17, 19], [20, 21, 22], [23, 24, 25, 26], [27, 28], [29, 31], [32, 33, 34], [35, 36], [37, 59, 60], [61], [62, 63], [64, 65, 38], [39, 40], [41], [42, 43], [44, 45], [46, 59, 60], [61], [62, 63], [64, 65, 47], [48, 49], [50, 51], [52], [53], [54], [55], [56]],
    [[0], [1, 2, 3], [4, 6, 7, 8], [9], [10], [11, 12], [13], [14], [15], [16], [17, 19], [20, 21, 22], [23, 24, 25, 26], [27, 28], [29, 30], [31], [32, 33, 34], [35, 36], [37, 59, 60], [61], [62, 63], [64, 65, 38], [39, 40], [41], [42, 43], [44, 45], [46, 59, 60], [61], [62, 63], [64, 65, 47], [48, 49], [50, 52], [53], [54], [55], [56]],
    [[0], [1, 2, 3], [4, 5], [6, 7, 8], [9], [10], [11, 12], [13], [14], [15], [16], [17, 18, 19], [20, 22], [23, 24, 25, 26], [27, 28], [29, 31], [32, 33, 34], [35, 36], [37, 59, 60], [61], [62, 63], [64, 65, 38], [39, 40], [41], [42, 43], [44, 45], [46, 59, 60], [61], [62, 63], [64, 65, 47], [48, 49], [50, 52], [53], [54], [55], [56]]] : List (List (List Nat))).getD f.val []

private def routeTrace (f : Fin 4) (i : Nat) : List Nat := (routeTraces f).getD i []

private def routeRet30 (f : Fin 4) (i : Nat) : Option Word :=
  let v := ([[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9444, 9444, 9444, 9444, 9444, 9444, 9444, 9444, 9480, 9480, 9480, 9480, 9480, 9480, 9480, 9480, 9480, 9480, 9480],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9444, 9444, 9444, 9444, 9444, 9444, 9444, 9444, 9480, 9480, 9480, 9480, 9480, 9480, 9480, 9480, 9480, 9480, 9480],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9444, 9444, 9444, 9444, 9444, 9444, 9444, 9444, 9480, 9480, 9480, 9480, 9480, 9480, 9480, 9480, 9480, 9480],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9444, 9444, 9444, 9444, 9444, 9444, 9444, 9444, 9480, 9480, 9480, 9480, 9480, 9480, 9480, 9480, 9480, 9480]] : List (List Nat)).getD f.val [] |>.getD i 0
  if v = 0 then none else some (BitVec.ofNat 64 v)

private def idxPC (k : Nat) : Word := VF_PC_route_deep + BitVec.ofNat 64 (4 * k)

private def slotPC (f : Fin 4) (i : Nat) := idxPC (routeSlotAt f i)

private def digitIn (f : Fin 4) (i : Nat) : Nat :=
  2640 + 8 * (if i = 0 then 0 else (routeDigitIndices f).getD (i-1) 0 + 1)

private def digitAtPad (f : Fin 4) (i : Nat) : Nat :=
  2640 + 8 * (routeDigitIndices f).getD i 0

private def adj1 (f : Fin 4) : Word := BitVec.ofNat 64 (8 * (f.val % 2))
private def adj3 (f : Fin 4) : Word := BitVec.ofNat 64 (8 * (f.val / 2))

private def adj15 (f : Fin 4) (i : Nat) : Word :=
  if routeSlotAt f i ≤ 32 then BitVec.ofNat 64 (8 * (f.val % 2 + f.val / 2))
  else BitVec.ofNat 64 (16 * (f.val / 2))

private theorem adj15_init (f : Fin 4) :
    adj15 f 0 = BitVec.ofNat 64 (8 * (f.val % 2 + f.val / 2)) := by
  fin_cases f <;> rfl

private def knownRegs (a b c d e g : Word) (r30 : Option Word) : RegFile :=
  let base := (((((RegFile.init.set .x5 (.c a)).set .x19 (.c b)).set .x28 (.c c)).set .x17
    (.c d)).set .x29 (.c e)).set .x15 (.c g)
  match r30 with | some v => base.set .x30 (.c v) | none => base

private def startState (f : Fin 4) (i : Nat) : SymState :=
  ⟨knownRegs (BitVec.ofNat 64 (digitIn f i)) (BitVec.ofNat 64 (pathOff f i - 16384))
    16384#64 (adj1 f) (adj3 f) (adj15 f i) (routeRet30 f i), [], []⟩

private def padModList : List Nat := [1, 90, 54, 540, 60, 36, 216, 72, 80, 16, 32, 320, 64, 128, 256, 512]
private def padShiftList : List Nat := [8, 9, 9, 10, 10, 10, 11, 11, 12, 12, 13, 14, 14, 15, 16, 17]
private def padMod (idx : Nat) : Nat := padModList.getD idx 1
private def padShift (idx : Nat) : Nat := padShiftList.getD idx 8

private def itemSteps (f : Fin 4) (i : Nat) : Nat :=
  (routeTrace f i).length + (16 - pathPadIndex f i) + 46

private def stepsTo (f : Fin 4) (i : Nat) : Nat := ((List.range i).map (itemSteps f)).sum

private theorem stepsTo_succ (f : Fin 4) (i : Nat) : stepsTo f (i+1) = stepsTo f i + itemSteps f i := by
  simp [stepsTo, List.range_succ]

private theorem stepsTo_le (f : Fin 4) : stepsTo f 36 ≤ 1966 := by
  fin_cases f <;> decide +kernel

private theorem start_eq {s : MachineState} {pc a b c d e g : Word} {r30 : Option Word}
    (hp : s.pc = pc)
    (h5 : s.getReg .x5 = a) (h19 : s.getReg .x19 = b) (h28 : s.getReg .x28 = c)
    (h17 : s.getReg .x17 = d) (h29 : s.getReg .x29 = e) (h15 : s.getReg .x15 = g)
    (h30 : ∀ v, r30 = some v → s.getReg .x30 = v) :
    (⟨knownRegs a b c d e g r30, [], []⟩ : SymState).toState s pc = s := by
  cases r30 with
  | none =>
    subst hp h5 h19 h28 h17 h29 h15
    apply MachineState.ext' <;> try rfl
    funext r; cases r <;> rfl
  | some v =>
    have hv : s.getReg .x30 = v := h30 v rfl
    subst hp h5 h19 h28 h17 h29 h15 hv
    apply MachineState.ext' <;> try rfl
    funext r; cases r <;> rfl

private def pathDst (j : Nat) : Addr :=
  ⟨some (.reg .x18), BitVec.ofNat 64 (160 + 8*j)⟩

private def cursor (i : Nat) := BitVec.ofNat 64 (0x3000 + 32*i)

private def pathClob : List Reg :=
  [.x3,.x4,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x18,.x19,.x28,.x29,.x30,.x31]

private def symTrace : List Nat → SymState → Option (SymState × Word × Nat)
  | [], _ => none
  | [k], st =>
    if k < 66 then
      match symRunAux {} ((pathRoutes.drop k).take 1) (idxPC k) 1 st with
      | some ⟨z, .c npc, _, 1, 1⟩ => if z.obl = [] then some (z, npc, 1) else none
      | _ => none
    else none
  | k :: m :: rest, st =>
    if k < 66 then
      match symRunAux {} ((pathRoutes.drop k).take 1) (idxPC k) 1 st with
      | some ⟨z, .c npc, _, 1, 1⟩ =>
        if z.obl = [] ∧ npc = idxPC m then
          match symTrace (m :: rest) z with
          | some (z', npc', n) => some (z', npc', n + 1)
          | none => none
        else none
      | _ => none
    else none

private theorem symTrace_sound {ts : List Nat} {st z : SymState} {npc : Word} {n : Nat}
    (h : symTrace ts st = some (z, npc, n)) (s : MachineState) :
    ∀ k rest, ts = k :: rest →
      Steps verifyImage (st.toState s (idxPC k)) n n (z.toState s npc) := by
  induction ts generalizing st z npc n with
  | nil => simp [symTrace] at h
  | cons k rest ih =>
    intro k' rest' heq
    cases heq
    cases rest with
    | nil =>
      simp only [symTrace] at h
      split_ifs at h with hk
      cases hrun : symRunAux {} ((pathRoutes.drop k).take 1) (idxPC k) 1 st with
      | none => simp [hrun] at h
      | some res =>
        rcases res with ⟨z1, pc1, stp1, ns1, nc1⟩
        rw [hrun] at h
        cases pc1 with
        | c p1 =>
          match ns1, nc1 with
          | 1, 1 =>
            change (if z1.obl = [] then some (z1, p1, 1) else none) = some (z, npc, n) at h
            split_ifs at h with ho
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have hcode : CodeAt verifyImage (idxPC k) ((pathRoutes.drop k).take 1) :=
              CodeAt.sub codeAt_pathRoutes k 1 (by rw [pathRoutes_length]; omega)
            exact (symRunAux_sound {} verifyImage s _ _ _ _ _ hrun hcode (by simp [ho])).1
          | 0, _ | _ + 2, _ | 1, 0 | 1, _ + 2 => cases h
        | _ => cases h
    | cons m rest2 =>
      simp only [symTrace] at h
      split_ifs at h with hk
      cases hrun : symRunAux {} ((pathRoutes.drop k).take 1) (idxPC k) 1 st with
      | none => simp [hrun] at h
      | some res =>
        rcases res with ⟨z1, pc1, stp1, ns1, nc1⟩
        rw [hrun] at h
        cases pc1 with
        | c p1 =>
          match ns1, nc1 with
          | 1, 1 =>
            change (if z1.obl = [] ∧ p1 = idxPC m then
              match symTrace (m :: rest2) z1 with
              | some (z', npc', n') => some (z', npc', n' + 1)
              | none => none else none) = some (z, npc, n) at h
            split_ifs at h with hok
            · obtain ⟨ho, rfl⟩ := hok
              cases hrest : symTrace (m :: rest2) z1 with
              | none => simp [hrest] at h
              | some tr =>
                rcases tr with ⟨z2, npc2, n2⟩
                rw [hrest] at h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl⟩ := h
                have hcode : CodeAt verifyImage (idxPC k) ((pathRoutes.drop k).take 1) :=
                  CodeAt.sub codeAt_pathRoutes k 1 (by rw [pathRoutes_length]; omega)
                have hs1 := (symRunAux_sound {} verifyImage s _ _ _ _ _ hrun hcode (by simp [ho])).1
                have hs2 := ih hrest m rest2 rfl
                exact (hs1.trans hs2).of_eq (Nat.add_comm 1 n2) (Nat.add_comm 1 n2)
          | 0, _ | _ + 2, _ | 1, 0 | 1, _ + 2 => cases h
        | _ => cases h

private def RouteOK (f : Fin 4) (i : Nat) : Prop :=
  ∃ (z : SymState),
    symTrace (routeTrace f i) (startState f i) = some (z, pathPadPC (pathPadIndex f i), (routeTrace f i).length) ∧
    (routeTrace f i).head? = some (routeSlotAt f i) ∧
    z.mem = [] ∧ z.obl = [] ∧
    regFilePreserved [.x5, .x15, .x17, .x19, .x28, .x29, .x30, .x31] z.regs = true ∧
    z.regs.get .x5 = .c (BitVec.ofNat 64 (digitAtPad f i)) ∧
    z.regs.get .x19 = .c (BitVec.ofNat 64 (pathOff f i - 16384)) ∧
    z.regs.get .x28 = .c 16384#64 ∧
    z.regs.get .x17 = .c (adj1 f) ∧
    z.regs.get .x29 = .c (adj3 f) ∧
    z.regs.get .x15 = .c (adj15 f (i+1)) ∧
    z.regs.get .x31 = .c (slotPC f (i+1)) ∧
    (∀ v, routeRet30 f (i+1) = some v → z.regs.get .x30 = .c v)

set_option maxHeartbeats 10000000 in
private theorem routes_checked (f : Fin 4) (i : Fin 36) : RouteOK f i.val := by
  fin_cases f <;> fin_cases i <;>
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by intro v hv; cases hv <;> rfl⟩

private theorem route_pad_match : ∀ (f : Fin 4) (i : Fin 36),
    padShift (pathPadIndex f i.val) = 128 - pathWidth f i.val ∧
    padMod (pathPadIndex f i.val) = (routeMods f).getD i.val 1 ∧
    digitAtPad f i.val + 8 = digitIn f (i.val + 1) ∧
    (routeTrace f i.val).length ≥ 1 := by
  decide +kernel

private def padHeadCode (idx : Nat) : List (BitVec 32) := pathPads.drop idx ++ pathCore.take 7

private def padHeadOK (idx : Nat) : Prop :=
  ∃ (z : SymState) (k : Stop),
    symRunAux {} (padHeadCode idx) (pathPadPC idx) 24
      ⟨RegFile.init.set .x28 (.c 16384#64), [], []⟩ =
      some ⟨z, .c 0x25b0#64, k, 23 - idx, 23 - idx⟩ ∧
    z.mem = [] ∧ z.obl = [] ∧
    regFilePreserved [.x10, .x11, .x12, .x28, .x29] z.regs = true ∧
    z.regs.get .x10 = .reg .x19 ∧
    z.regs.get .x11 = .bin .add (.reg .x8) (.bin .sll (.bin .srl (.reg .x19) (.c 6#64)) (.c 3#64)) ∧
    z.regs.get .x12 = .reg .x29 ∧
    z.regs.get .x28 = .c (BitVec.ofNat 64 (padMod idx)) ∧
    z.regs.get .x29 = .c (BitVec.ofNat 64 (padShift idx))

private theorem padHead_checked (idx : Fin 16) : padHeadOK idx.val := by
  fin_cases idx <;> exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem codeAt_pathEngine_loc : CodeAt verifyImage 0x2554#64 pathEngine := by
  have hz : pathPadIndex 0 29 = 0 := by decide +kernel
  have h := codeAt_pathPad 0 29
  rw [hz] at h
  simpa [pathPadPC, pathPadCode] using h

private theorem codeAt_padHead {idx : Nat} (hidx : idx < 16) :
    CodeAt verifyImage (pathPadPC idx) (padHeadCode idx) := by
  have hp : pathPads.length = 16 := by decide
  have hc : pathCore.length = 31 := by decide
  have hlen : idx + (23 - idx) ≤ pathEngine.length := by rw [pathEngine_length]; omega
  have heq : (pathEngine.drop idx).take (23 - idx) = padHeadCode idx := by
    unfold pathEngine padHeadCode
    rw [List.drop_append_of_le_length (by omega),
      List.take_append (i := 23 - idx),
      List.take_of_length_le (by rw [List.length_drop]; omega),
      show 23 - idx - (pathPads.drop idx).length = 7 by rw [List.length_drop]; omega]
  simpa only [heq, pathPadPC] using CodeAt.sub codeAt_pathEngine_loc idx (23 - idx) hlen

private def bitextCode : List (BitVec 32) := (wireFieldBody.drop 6).take 15
shrincs_block pathJalBitext := symRun {} [0xd39ff1ef#32] 0x25b0#64 1
shrincs_block pathBitextBody := symRun {} (bitextCode.take 14) 0x22e8#64 14
shrincs_block pathBitextRet := symRun {} (bitextCode.drop 14) 0x2320#64 1
shrincs_block pathTailBlk := symRun {} (pathCore.drop 8) 0x25b4#64 23

private theorem bitext_xor_mod (n : Nat) :
    (BitVec.ofNat 64 n ^^^ 63#64).toNat % 64 = 63 - n % 64 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [show (64 : Nat) = 2 ^ 6 from rfl, Nat.testBit_mod_two_pow]
  by_cases h6 : j < 6
  · simp only [decide_eq_true h6, Bool.true_and, BitVec.toNat_xor, Nat.testBit_xor,
      BitVec.toNat_ofNat, Nat.testBit_mod_two_pow, decide_eq_true (show j < 64 by omega)]
    have hsub : ∀ a : Fin 64, (a.val.testBit j ^^ (63 : Nat).testBit j) = (63 - a.val).testBit j := by
      interval_cases j <;> decide
    have := hsub ⟨n % 64, Nat.mod_lt _ (by decide)⟩
    have hm : (n % 64).testBit j = n.testBit j := by
      rw [show (64 : Nat) = 2 ^ 6 from rfl, Nat.testBit_mod_two_pow, decide_eq_true h6, Bool.true_and]
    rw [hm] at this
    rw [show (2 ^ 6 : Nat) = 64 from rfl]
    simp only [decide_eq_true (show j < 64 by omega), Bool.true_and]
    exact this
  · simp only [decide_eq_false h6, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : 63 - n % 64 < 2 ^ 6) (Nat.pow_le_pow_right (by decide) (by omega)))).symm

private theorem remu_neg_mod : ∀ idx : Fin 16,
    let m := BitVec.ofNat 64 (padMod idx.val)
    rv64_remu (0#64 - m) m = BitVec.ofNat 64 (2 ^ 64 % padMod idx.val) := by
  decide +kernel

private theorem idxPC_even : ∀ k : Fin 66, idxPC k.val &&& ~~~1#64 = idxPC k.val := by
  decide +kernel

private theorem routeBits_len (f : Fin 4) : (routeBits f).length = 36 := by
  fin_cases f <;> decide +kernel

private theorem routeSlot_succ_lt : ∀ (f : Fin 4) (j : Fin 36), routeSlotAt f (j.val + 1) < 66 := by
  decide +kernel

private theorem ret30_zero (f : Fin 4) : routeRet30 f 0 = none := by
  fin_cases f <;> rfl

private theorem slot_entry (f : Fin 4) : slotPC f 0 = pathRouteEntry f := by
  fin_cases f <;> rfl

private theorem pathOff_zero (f : Fin 4) : pathOff f 0 - 16384 = 300 := by
  fin_cases f <;> decide +kernel

private theorem pathDst_eq {s : MachineState} {i : Nat}
    (hs : s.getReg .x18 = cursor i) (j : Nat) :
    (pathDst j).eval s = BitVec.ofNat 64 (mnodeA i + 8*j) := by
  simp only [pathDst, Addr.eval, E.eval, hs, mnodeA, cursor]
  rw [bv_ofNat_add]
  congr 1
  omega

private theorem cursor_next (i : Nat) : cursor i + 32#64 = cursor (i+1) := by
  unfold cursor
  rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add]
  congr 1

private theorem path_store {s t : MachineState} {i v m : Nat} (hi : i < 36)
    (hm : ∀ a, t.getMem a =
        if a = BitVec.ofNat 64 (mnodeA i+24) then BitVec.ofNat 64 (2^64 % m)
        else if a = BitVec.ofNat 64 (mnodeA i+16) then BitVec.ofNat 64 m
        else if a = BitVec.ofNat 64 (mnodeA i+8) then BitVec.ofNat 64 (v / 2^64)
        else if a = BitVec.ofNat 64 (mnodeA i) then BitVec.ofNat 64 v else s.getMem a) :
    SlotAt t (mnodeA i) v m ∧
      ∀ a : Word, a.toNat < mnodeA i ∨ mnodeA (i+1) ≤ a.toNat → t.getMem a = s.getMem a := by
  have ha : mnodeA i < 0x3520 := by unfold mnodeA; omega
  have ne {j k : Nat} (hj : j ≤ 24) (hk : k ≤ 24) (hn : j ≠ k) :
      BitVec.ofNat 64 (mnodeA i+j) ≠ BitVec.ofNat 64 (mnodeA i+k) := by
    intro he
    have := congrArg BitVec.toNat he
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
    omega
  constructor
  · have z (k : Nat) (hk : k ≤ 24) (hp : 0 < k) :
        BitVec.ofNat 64 (mnodeA i) ≠ BitVec.ofNat 64 (mnodeA i+k) :=
      ne (j := 0) (by decide) hk (by omega)
    constructor <;> simp only [hm, if_true, z 24 (by decide) (by decide), z 16 (by decide) (by decide),
      z 8 (by decide) (by decide), ne (j := 8) (k := 24) (by decide) (by decide) (by decide),
      ne (j := 8) (k := 16) (by decide) (by decide) (by decide),
      ne (j := 16) (k := 24) (by decide) (by decide) (by decide), if_false]
  · intro a hout
    have : mnodeA (i+1) = mnodeA i + 32 := by unfold mnodeA; omega
    rw [hm, if_neg, if_neg, if_neg, if_neg] <;> rintro rfl <;>
      rw [bv_ofNat_toNat_of_lt (by omega)] at hout <;> omega

private def route (p : HTPos) : Fin 4 := ⟨p.flags, (slot_mod_spec p).1⟩

private def PathDigits (s : MachineState) (p : ParsedSig) :=
  ∀ i : Fin N_MERKLE, s.getMem (BitVec.ofNat 64 (0x4000 + 8 * (143 + i.val))) = BitVec.ofNat 64 (p.hi i)

private theorem shift_width {w : Nat} (hl : 64 < w) (hu : w < 128) :
    (BitVec.ofNat 64 w).toNat % 64 = w - 64 := by
  rw [bv_ofNat_toNat_of_lt (by omega)]
  omega

set_option maxHeartbeats 1000000 in
private theorem path_step {s : MachineState} {raw : Sig} {sg : ParsedSig} (p : HTPos)
    {i : Nat} (hi : i < 36) (chk : RouteOK (route p) i)
    (hp : s.pc = slotPC (route p) i) (hs : readBuffer s 80 2754 = raw) (hd : decodeSig raw = some sg)
    (h8 : s.getReg .x8 = 0x850#64) (h9 : s.getReg .x9 = 0x4000#64)
    (h18 : s.getReg .x18 = cursor i) (hg : PathDigits s sg)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 (digitIn (route p) i))
    (h19 : s.getReg .x19 = BitVec.ofNat 64 (pathOff (route p) i - 16384))
    (h28 : s.getReg .x28 = 16384#64)
    (h17 : s.getReg .x17 = adj1 (route p)) (h29 : s.getReg .x29 = adj3 (route p))
    (h15 : s.getReg .x15 = adj15 (route p) i)
    (h30 : ∀ v, routeRet30 (route p) i = some v → s.getReg .x30 = v) :
    ∃ t, Steps verifyImage s (itemSteps (route p) i) (itemSteps (route p) i + 12) t ∧
      t.pc = slotPC (route p) (i+1) ∧
      RegsPreserved pathClob s t ∧ t.getReg .x18 = cursor (i+1) ∧
      t.getReg .x5 = BitVec.ofNat 64 (digitIn (route p) (i+1)) ∧
      t.getReg .x19 = BitVec.ofNat 64 (pathOff (route p) (i+1) - 16384) ∧
      t.getReg .x28 = 16384#64 ∧
      t.getReg .x17 = adj1 (route p) ∧ t.getReg .x29 = adj3 (route p) ∧
      t.getReg .x15 = adj15 (route p) (i+1) ∧
      (∀ v, routeRet30 (route p) (i+1) = some v → t.getReg .x30 = v) ∧
      SlotAt t (mnodeA i) (slotBase p sg i) (slotMod p i) ∧
      ∀ a : Word, a.toNat < mnodeA i ∨ mnodeA (i+1) ≤ a.toNat → t.getMem a = s.getMem a := by
  let f := route p
  obtain ⟨sz, htr, hhead, hm_z, ho_z, hkeep_z, hz5, hz19, hz28, hz17, hz29, hz15, hz31, hz30⟩ := chk
  let pidx := pathPadIndex f i
  have hpidx : pidx < 16 := by unfold pidx pathPadIndex; omega
  obtain ⟨hsh_eq, hmod_eq, hdig_eq, _⟩ := route_pad_match f ⟨i, hi⟩
  let off := OFF_STREAM + slotOff p i
  let w := slotWidth p i
  let idx := slotIndex p i
  let m := slotMod p i
  have hoff_eq : pathOff f i = off := by simp only [f, route, pathOff, off, slotOff, (route_layout p).2]
  have hw_eq : pathWidth f i = w := by simp only [f, route, pathWidth, w, slotWidth, (route_layout p).2]
  have hm_eq : (routeMods f).getD i 1 = m := by simp only [f, route, m, slotMod, (route_layout p).1]
  have hsh : padShift pidx = 128 - w := by rw [← hw_eq]; exact hsh_eq
  have hmod : padMod pidx = m := by rw [← hm_eq]; exact hmod_eq
  have hidx_eq : (routeDigitIndices f).getD i 0 = idx := rfl
  have hk : idx < N_MERKLE := ((slot_order_spec _ (slot_mod_spec p).1).1 _ hi).1
  have hw : 64 < w ∧ w < 128 := by have := slotBits_le p i; unfold w slotWidth; omega
  have hoff_lo : 16384 ≤ off := by change 16384 ≤ 16684 + slotOff p i; omega
  have hb : off + w ≤ 22032 := by
    have h := slot_end p hi
    change slotOff p i + slotWidth p i ≤ 4145 at h
    change 16684 + slotOff p i + slotWidth p i ≤ 22032
    omega

  cases hts : routeTrace f i with
  | nil => rw [hts] at hhead; cases hhead
  | cons k0 krest =>
    have hk0 : k0 = routeSlotAt f i := by
      rw [hts] at hhead
      exact Option.some.inj hhead
    rw [hts] at htr
    have st1 := symTrace_sound htr s k0 krest rfl
    have es : (startState f i).toState s (idxPC k0) = s := by
      rw [hk0]; exact start_eq hp h5 h19 h28 h17 h29 h15 h30
    rw [es] at st1
    let u1 := sz.toState s (pathPadPC pidx)
    have hr1 : RegsPreserved [.x5, .x15, .x17, .x19, .x28, .x29, .x30, .x31] s u1 :=
      SymState.regsPreserved hkeep_z s _
    have hm1 : ∀ a, u1.getMem a = s.getMem a := by intro a; simp [u1, SymState.toState_getMem, hm_z, memEval]
    have u1_5 : u1.getReg .x5 = BitVec.ofNat 64 (digitAtPad f i) := by
      rw [SymState.toState_getReg, hz5]; rfl
    have u1_19 : u1.getReg .x19 = BitVec.ofNat 64 (off - 16384) := by
      rw [SymState.toState_getReg, hz19, hoff_eq]; rfl
    have u1_28 : u1.getReg .x28 = 16384#64 := by rw [SymState.toState_getReg, hz28]; rfl
    have u1_17 : u1.getReg .x17 = adj1 f := by rw [SymState.toState_getReg, hz17]; rfl
    have u1_29 : u1.getReg .x29 = adj3 f := by rw [SymState.toState_getReg, hz29]; rfl
    have u1_15 : u1.getReg .x15 = adj15 f (i+1) := by rw [SymState.toState_getReg, hz15]; rfl
    have u1_31 : u1.getReg .x31 = slotPC f (i+1) := by rw [SymState.toState_getReg, hz31]; rfl
    have u1_30 : ∀ v, routeRet30 f (i+1) = some v → u1.getReg .x30 = v := by
      intro v hv; rw [SymState.toState_getReg, hz30 v hv]; rfl
    have u1_8 : u1.getReg .x8 = 0x850#64 := (hr1 .x8 (by decide)).trans h8
    have u1_9 : u1.getReg .x9 = 0x4000#64 := (hr1 .x9 (by decide)).trans h9
    have u1_18 : u1.getReg .x18 = cursor i := (hr1 .x18 (by decide)).trans h18

    obtain ⟨sp, kp, hph, hpm, hpo, hpkeep, hp10, hp11, hp12, hp28, hp29⟩ := padHead_checked ⟨pidx, hpidx⟩
    have st2 := (symRunAux_sound {} verifyImage u1 _ _ _ _ _ hph (codeAt_padHead hpidx) (by simp [hpo])).1
    have ep : (⟨RegFile.init.set .x28 (.c 16384#64), [], []⟩ : SymState).toState u1 (pathPadPC pidx) = u1 := by
      apply MachineState.ext' <;> try rfl
      funext r; cases r <;> first | rfl | exact u1_28.symm
    rw [ep] at st2
    let u2 := sp.toState u1 0x25b0#64
    have hr2 : RegsPreserved [.x10, .x11, .x12, .x28, .x29] u1 u2 := SymState.regsPreserved hpkeep u1 _
    have hm2 : ∀ a, u2.getMem a = s.getMem a := by
      intro a; simp [u2, SymState.toState_getMem, hpm, hm1, memEval]
    have u2_10 : u2.getReg .x10 = BitVec.ofNat 64 (off - 16384) := by
      rw [SymState.toState_getReg, hp10]; exact u1_19
    have u2_11 : u2.getReg .x11 = BitVec.ofNat 64 (80 + 8 * (off / 64)) := by
      rw [SymState.toState_getReg, hp11]
      change u1.getReg .x8 + ((u1.getReg .x19 >>> 6) <<< 3) = _
      rw [u1_8, u1_19]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
        bv_ofNat_toNat_of_lt (n := off - 16384) (by omega),
        show (off - 16384) >>> 6 <<< 3 = (off - 16384) / 64 * 8 by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow],
        bv_ofNat_toNat_of_lt (n := 80 + 8 * (off / 64)) (by omega),
        Nat.mod_eq_of_lt (show (off - 16384) / 64 * 8 < 2 ^ 64 by omega)]
      show (2128 + (off - 16384) / 64 * 8) % 2 ^ 64 = 80 + 8 * (off / 64)
      have hdiv : (off - 16384) / 64 + 256 = off / 64 := by omega
      have hlt : 2128 + (off - 16384) / 64 * 8 < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
    have u2_12 : u2.getReg .x12 = adj3 f := by rw [SymState.toState_getReg, hp12]; exact u1_29
    have u2_28 : u2.getReg .x28 = BitVec.ofNat 64 m := by rw [SymState.toState_getReg, hp28, hmod]; rfl
    have u2_29 : u2.getReg .x29 = BitVec.ofNat 64 (128 - w) := by rw [SymState.toState_getReg, hp29, hsh]; rfl

    have st3 := symRun_sound pathJalBitext (CodeAt.sub codeAt_pathEngine_loc 23 1 (by rw [pathEngine_length]; decide)) u2 rfl trivial
    let u3 := pathJalBitext.res.toState u2
    have hr3 : RegsPreserved [.x3] u2 u3 := SymState.regsPreserved rfl u2 _
    have hm3 : ∀ a, u3.getMem a = s.getMem a := fun a => hm2 a
    have u3_3 : u3.getReg .x3 = 0x25b4#64 := rfl
    have u3_10 : u3.getReg .x10 = BitVec.ofNat 64 (off - 16384) := (hr3 .x10 (by decide)).trans u2_10
    have u3_11 : u3.getReg .x11 = BitVec.ofNat 64 (80 + 8 * (off / 64)) := (hr3 .x11 (by decide)).trans u2_11
    have u3_29 : u3.getReg .x29 = BitVec.ofNat 64 (128 - w) := (hr3 .x29 (by decide)).trans u2_29

    have va (j : Nat) (hj : j ≤ 2) : accessValid (BitVec.ofNat 64 (80 + 8 * (off / 64 + j))) 8 = true :=
      accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
    have ob_b : pathBitextBody.res.obligs u3 := by
      simp only [Result.obligs, pathBitextBody.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u3_11,
        BitVec.add_zero, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl,
        show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
      refine ⟨?_, ?_, ?_⟩
      · simpa [show 80 + 8 * (off / 64) + 16 = 80 + 8 * (off / 64 + 2) by omega] using va 2 (by decide)
      · simpa [show 80 + 8 * (off / 64) + 8 = 80 + 8 * (off / 64 + 1) by omega] using va 1 (by decide)
      · simpa using va 0 (by decide)
    have st4 := symRun_sound pathBitextBody (CodeAt.sub codeAt_fieldBody 6 14 (by decide)) u3 rfl ob_b
    let u4 := pathBitextBody.res.toState u3
    have hr4 : RegsPreserved [.x4, .x6, .x7, .x11, .x16] u3 u4 := SymState.regsPreserved rfl u3 _
    have st5 := symRun_sound pathBitextRet (CodeAt.sub codeAt_fieldBody 20 1 (by decide)) u4 rfl trivial
    let u5 := pathBitextRet.res.toState u4
    have u5_p : u5.pc = 0x25b4#64 := by
      change u4.getReg .x3 &&& ~~~1#64 = _
      rw [(hr4 .x3 (by decide)).trans u3_3]; decide
    have hr5 : RegsPreserved [] u4 u5 := SymState.regsPreserved rfl u4 _
    have hm5 : ∀ a, u5.getMem a = s.getMem a := fun a => hm3 a
    have hpair := path_pair h8 hs hw.1 hw.2 hb
    have hsh_off : (BitVec.ofNat 64 (off - 16384)).toNat % 64 = off % 64 := by
      rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsh_xor : (BitVec.ofNat 64 (off - 16384) ^^^ 63#64).toNat % 64 = 63 - off % 64 := by
      rw [bitext_xor_mod]; omega
    have hsh_trim : (BitVec.ofNat 64 (128 - w)).toNat % 64 = 128 - w := by
      rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    have hload (j : Nat) : s.getMem (BitVec.ofNat 64 (80 + 8 * (off / 64 + j))) =
        (src 2048#64 off j).toE.ld.eval s := by
      simp only [E.eval, Addr.toE_eval, src_eq 2048#64 h8]
    have u5_6 : u5.getReg .x6 = BitVec.ofNat 64 (raw.extractLsb' off w).toNat := by
      have : u5.getReg .x6 = u4.getReg .x6 := hr5 .x6 (by decide)
      rw [this]
      have h0 : (pathPart off 0).eval s = BitVec.ofNat 64 (raw.extractLsb' off w).toNat := hpair.1
      simp only [pathPart, E.eval, BinOp.eval, Addr.toE_eval, src_eq 2048#64 h8,
        shift_val (by omega : off % 64 < 64), shift_val (by omega : 63 - off % 64 < 64),
        show (1#64 : Word).toNat % 64 = 1 from rfl, Nat.add_zero] at h0
      simp only [u4, Result.toState_getReg, pathBitextBody.res, RegFile.get, E.eval, BinOp.eval,
        u3_10, u3_11, hm3, BitVec.add_zero, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl,
        bv_ofNat_add, hsh_off, hsh_xor, show (1#64 : Word).toNat % 64 = 1 from rfl]
      rw [show 80 + 8 * (off / 64) + 8 = 80 + 8 * (off / 64 + 1) by omega]
      exact h0
    have u5_7 : u5.getReg .x7 = BitVec.ofNat 64 ((raw.extractLsb' off w).toNat / 2 ^ 64) := by
      have : u5.getReg .x7 = u4.getReg .x7 := hr5 .x7 (by decide)
      rw [this]
      have h1 : (pathHigh off w).eval s = BitVec.ofNat 64 ((raw.extractLsb' off w).toNat / 2 ^ 64) := hpair.2
      simp only [pathHigh, pathPart, E.eval, BinOp.eval, Addr.toE_eval, src_eq 2048#64 h8,
        shift_val (by omega : off % 64 < 64), shift_val (by omega : 63 - off % 64 < 64),
        shift_val (by omega : 128 - w < 64), show (1#64 : Word).toNat % 64 = 1 from rfl] at h1
      simp only [u4, Result.toState_getReg, pathBitextBody.res, RegFile.get, E.eval, BinOp.eval,
        u3_10, u3_11, u3_29, hm3, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl,
        show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add, hsh_off, hsh_xor, hsh_trim,
        show (1#64 : Word).toNat % 64 = 1 from rfl]
      rw [show 80 + 8 * (off / 64) + 8 = 80 + 8 * (off / 64 + 1) by omega,
        show 80 + 8 * (off / 64) + 16 = 80 + 8 * (off / 64 + 2) by omega]
      exact h1
    have r25 : RegsPreserved [.x3, .x4, .x6, .x7, .x11, .x16] u2 u5 :=
      ((hr3.mono (by decide)).trans (hr4.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hr5.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have u5_5 : u5.getReg .x5 = BitVec.ofNat 64 (digitAtPad f i) := (r25 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans u1_5)
    have u5_9 : u5.getReg .x9 = 0x4000#64 := (r25 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans u1_9)
    have u5_12 : u5.getReg .x12 = adj3 f := (r25 .x12 (by decide)).trans u2_12
    have u5_18 : u5.getReg .x18 = cursor i := (r25 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans u1_18)
    have u5_19 : u5.getReg .x19 = BitVec.ofNat 64 (off - 16384) := (r25 .x19 (by decide)).trans ((hr2 .x19 (by decide)).trans u1_19)
    have u5_28 : u5.getReg .x28 = BitVec.ofNat 64 m := (r25 .x28 (by decide)).trans u2_28
    have u5_29 : u5.getReg .x29 = BitVec.ofNat 64 (128 - w) := (r25 .x29 (by decide)).trans u2_29
    have u5_31 : u5.getReg .x31 = slotPC f (i+1) := (r25 .x31 (by decide)).trans ((hr2 .x31 (by decide)).trans u1_31)

    have hidx36 : idx < 36 := hk
    have hdig_addr : u5.getReg .x9 + u5.getReg .x5 + 18446744073709550120#64 =
        BitVec.ofNat 64 (0x4000 + 8 * (143 + idx)) := by
      rw [u5_9, u5_5, digitAtPad, hidx_eq]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, show (0x4000#64 : Word).toNat = 0x4000 from rfl,
        show (18446744073709550120#64 : Word).toNat = 2 ^ 64 - 1496 from rfl,
        bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      omega
    have ob_t : pathTailBlk.res.obligs u5 := by
      simp only [Result.obligs, pathTailBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        BinOp.eval, u5_18, cursor, hdig_addr, bv_ofNat_add]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
      · exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
      · exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
      · exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
      · exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
    have st6 := symRun_sound pathTailBlk (CodeAt.sub codeAt_pathEngine_loc 24 23 (by rw [pathEngine_length])) u5 u5_p ob_t
    let t := pathTailBlk.res.toState u5
    have hr6 : RegsPreserved [.x5, .x6, .x7, .x10, .x12, .x13, .x14, .x16, .x18, .x19, .x28, .x29] u5 t :=
      SymState.regsPreserved rfl u5 _
    have r_all : RegsPreserved pathClob s t :=
      ((hr1.mono (by decide)).trans (hr2.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        ((r25.mono (by decide)).trans (hr6.mono (by decide)) (fun _ h => h) (fun _ h => h))
        (fun _ h => h) (fun _ h => h)
    have tp : t.pc = slotPC f (i+1) := by
      change u5.getReg .x31 &&& ~~~1#64 = _
      rw [u5_31]; unfold slotPC
      exact idxPC_even ⟨routeSlotAt f (i+1), routeSlot_succ_lt f ⟨i, hi⟩⟩
    have hs3_n : pathJalBitext.res.steps = 1 := rfl
    have hs3_c : pathJalBitext.res.cycles = 1 := rfl
    have hs4_n : pathBitextBody.res.steps = 14 := rfl
    have hs4_c : pathBitextBody.res.cycles = 14 := rfl
    have hs5_n : pathBitextRet.res.steps = 1 := rfl
    have hs5_c : pathBitextRet.res.cycles = 1 := rfl
    have hs6_n : pathTailBlk.res.steps = 23 := rfl
    have hs6_c : pathTailBlk.res.cycles = 35 := rfl
    have trace : Steps verifyImage s (itemSteps f i) (itemSteps f i + 12) t :=
      ((((st1.trans st2).trans st3).trans st4).trans (st5.trans st6)).of_eq
        (by rw [hs3_n, hs4_n, hs5_n, hs6_n]; unfold itemSteps; rw [hts]; simp only [List.length_cons]; dsimp only [pidx]; omega)
        (by rw [hs3_c, hs4_c, hs5_c, hs6_c]; unfold itemSteps; rw [hts]; simp only [List.length_cons]; dsimp only [pidx]; omega)
    have t18 : t.getReg .x18 = cursor (i+1) := by
      change u5.getReg .x18 + 32#64 = _; rw [u5_18, cursor_next]
    have t5 : t.getReg .x5 = BitVec.ofNat 64 (digitIn f (i+1)) := by
      change u5.getReg .x5 + 8#64 = _
      rw [u5_5, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, hdig_eq]
    have t19 : t.getReg .x19 = BitVec.ofNat 64 (pathOff f (i+1) - 16384) := by
      change u5.getReg .x19 + (128#64 - u5.getReg .x29) = _
      rw [u5_19, u5_29]
      have hrl := routeBits_len f
      have hpo : pathOff f (i+1) = off + w := by
        rw [← hoff_eq, ← hw_eq]; unfold pathOff pathWidth
        have hi_rl : i < (routeBits f).length := by rw [hrl]; exact hi
        rw [List.take_add_one, List.getElem?_eq_getElem hi_rl]
        simp only [Option.toList_some, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_rl, Option.getD_some]
        omega
      rw [hpo]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (by omega), show (128#64 : Word).toNat = 128 from rfl,
        bv_ofNat_toNat_of_lt (by omega)]
      omega
    have t28 : t.getReg .x28 = 16384#64 := rfl
    have t17 : t.getReg .x17 = adj1 f := (hr6 .x17 (by decide)).trans ((r25 .x17 (by decide)).trans ((hr2 .x17 (by decide)).trans u1_17))
    have t29 : t.getReg .x29 = adj3 f := u5_12
    have t15 : t.getReg .x15 = adj15 f (i+1) := (hr6 .x15 (by decide)).trans ((r25 .x15 (by decide)).trans ((hr2 .x15 (by decide)).trans u1_15))
    have t30 : ∀ v, routeRet30 f (i+1) = some v → t.getReg .x30 = v := fun v hv =>
      (hr6 .x30 (by decide)).trans ((r25 .x30 (by decide)).trans ((hr2 .x30 (by decide)).trans (u1_30 v hv)))
    refine ⟨t, trace, tp, r_all, t18, t5, t19, t28, t17, t29, t15, t30, path_store hi ?_⟩
    intro a
    have ed : u5.getMem (BitVec.ofNat 64 (0x4000 + 8 * (143 + idx))) = BitVec.ofNat 64 (sg.hi ⟨idx, hk⟩) := by
      rw [hm5]; exact hg ⟨idx, hk⟩
    have hrem : rv64_remu (0#64 - BitVec.ofNat 64 m) (BitVec.ofNat 64 m) = BitVec.ofNat 64 (2 ^ 64 % m) := by
      rw [← hmod]; exact remu_neg_mod ⟨pidx, hpidx⟩
    have hsw : (128#64 - BitVec.ofNat 64 (128 - w)).toNat % 64 = w - 64 := by
      rw [show (128#64 - BitVec.ofNat 64 (128 - w) : Word) = BitVec.ofNat 64 w by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega),
          show (128#64 : Word).toNat = 128 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega]
      exact shift_width hw.1 hw.2
    obtain ⟨lo, high⟩ := slot_product hd p hi hk
    simp only [t, Result.toState_getMem, pathTailBlk.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hdig_addr, ed, u5_6, u5_7, u5_28, u5_29, hsw, hrem, hm5, u5_18, cursor, mnodeA, bv_ofNat_add]
    simp only [show 12288 + 32 * i + 184 = 12448 + 32 * i + 24 by omega,
      show 12288 + 32 * i + 176 = 12448 + 32 * i + 16 by omega,
      show 12288 + 32 * i + 168 = 12448 + 32 * i + 8 by omega,
      show 12288 + 32 * i + 160 = 12448 + 32 * i by omega]
    rw [lo, high]
    rfl

private theorem keep_slot {s t : MachineState} {j v m : Nat}
    (h : SlotAt s (mnodeA j) v m) (hj : j < 36)
    (keep : ∀ a : Word, a.toNat < mnodeA (j+1) → t.getMem a = s.getMem a) :
    SlotAt t (mnodeA j) v m := by
  obtain ⟨hl,hh,hm,hr⟩ := h
  constructor <;> rw [keep] <;> first | assumption |
    (unfold mnodeA; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)

private theorem path_prefix {s : MachineState} {raw : Sig} {sg : ParsedSig} (p : HTPos)
    (hp : s.pc = pathRouteEntry (route p)) (hs : readBuffer s 80 2754 = raw) (hd : decodeSig raw = some sg)
    (h8 : s.getReg .x8 = 0x850#64) (h9 : s.getReg .x9 = 0x4000#64)
    (h18 : s.getReg .x18 = 0x3000#64) (hg : PathDigits s sg)
    (h5 : s.getReg .x5 = 2640#64) (h19 : s.getReg .x19 = 300#64)
    (h28 : s.getReg .x28 = 16384#64)
    (h17 : s.getReg .x17 = adj1 (route p)) (h29 : s.getReg .x29 = adj3 (route p))
    (h15 : s.getReg .x15 = adj15 (route p) 0) :
    ∀ i ≤ 36, let n := stepsTo (route p) i
    ∃ t, Steps verifyImage s n (n + 12*i) t ∧ t.pc = slotPC (route p) i ∧
      RegsPreserved pathClob s t ∧ t.getReg .x18 = cursor i ∧
      t.getReg .x5 = BitVec.ofNat 64 (digitIn (route p) i) ∧
      t.getReg .x19 = BitVec.ofNat 64 (pathOff (route p) i - 16384) ∧
      t.getReg .x28 = 16384#64 ∧
      t.getReg .x17 = adj1 (route p) ∧ t.getReg .x29 = adj3 (route p) ∧
      t.getReg .x15 = adj15 (route p) i ∧
      (∀ v, routeRet30 (route p) i = some v → t.getReg .x30 = v) ∧
      MemEqOutside [(0x30a0, 0x3520)] s t ∧
      ∀ j < i, SlotAt t (mnodeA j) (slotBase p sg j) (slotMod p j) := by
  intro i
  induction i with
  | zero =>
    intro _ n
    refine ⟨s, Steps.refl s, ?_, RegsPreserved.refl _ s, h18, h5, ?_, h28, h17, h29, h15,
      (fun v hv => by rw [ret30_zero (route p)] at hv; cases hv), MemEqOutside.refl _ s, by intros; omega⟩
    · rw [slot_entry]; exact hp
    · rw [pathOff_zero]; exact h19
  | succ i ih =>
    intro hi n
    obtain ⟨u, st, pu, ru, cu, u5, u19, u28, u17, u29, u15, u30, mu, old⟩ := ih (by omega)
    have gu : PathDigits u sg := by
      intro j
      have hj : j.val < 36 := j.isLt
      rw [mu _ (by
        intro a ha
        rw [List.mem_singleton.1 ha, bv_ofNat_toNat_of_lt (by omega)]
        right
        change 0x3520 ≤ _
        omega)]
      exact hg j
    obtain ⟨t, st', pt, rt, ct, t5, t19, t28, t17, t29, t15, t30, new, keep⟩ := path_step p hi (routes_checked _ ⟨i,hi⟩) pu
      ((keep_sig mu (by decide) (by decide)).trans hs) hd
      ((ru _ (by decide)).trans h8) ((ru _ (by decide)).trans h9) cu gu u5 u19 u28 u17 u29 u15 u30
    refine ⟨t, (st.trans st').of_eq (by unfold n; rw [stepsTo_succ]) ?_, pt,
      ru.trans rt (fun _ h => h) (fun _ h => h), ct, t5, t19, t28, t17, t29, t15, t30, mu.trans ?_, ?_⟩
    · unfold n
      rw [stepsTo_succ]
      omega
    · intro a ha
      have hh : a.toNat < 0x30a0 ∨ 0x3520 ≤ a.toNat := ha _ List.mem_cons_self
      exact keep _ (by unfold mnodeA; omega)
    · intro j hj
      by_cases e : j = i
      · subst j; exact new
      exact keep_slot (old j (by omega)) (by omega) (fun a h => keep a (.inl (by unfold mnodeA at *; omega)))

private theorem path_return (f : Fin 4) (s : MachineState) (hp : s.pc = slotPC f 36) :
    ∃ t, Steps verifyImage s 2 2 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = 1#64 ∧
      RegsPreserved [.x10] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hc : CodeAt verifyImage (slotPC f 36) pathRet := by
    have e : routeSlotAt f 36 = 57 := by fin_cases f <;> rfl
    have h : (pathRoutes.drop 57).take 2 = pathRet := by decide +kernel
    have g := CodeAt.sub codeAt_pathRoutes 57 2 (by rw [pathRoutes_length]; decide)
    rw [h] at g
    rw [slotPC, idxPC, e]
    exact g
  let r : Result := ⟨⟨RegFile.init.set .x10 (.c 1#64), [], []⟩,
    .bin .and (.reg .x1) (.c (~~~1#64)), .jump, 2, 2⟩
  have h : symRun {} pathRet (slotPC f 36) 2 = some r := rfl
  have st := symRun_sound h hc s hp (by simp [Result.obligs, r, Oblig.all])
  exact ⟨_, st, rfl, rfl, SymState.regsPreserved rfl s _, fun _ => rfl⟩

theorem pathSlots_spec : PathSpec := by
  intro s raw sg p hp hs hd h1 h3 hg
  obtain ⟨u, k, hk, st, pu, u8, u9, u18, u5, u19, u28, u17, u29, u15, ra, hm, ru⟩ := path_dispatch_frame s p hp h1 h3
  have mu : MemEqOutside [(0x30a0, 0x3520)] s u := by
    intro a _
    exact congrFun hm a
  have gu : PathDigits u sg := fun i => (congrFun hm _).trans (hg i)
  obtain ⟨v, stv, pv, rv, _, _, _, _, _, _, _, _, mv, slots⟩ := path_prefix p pu
    ((keep_sig mu (by decide) (by decide)).trans hs) hd u8 u9 u18 gu u5 u19 u28 u17 u29
      (by rw [adj15_init]; exact u15) 36 le_rfl
  obtain ⟨t, stt, pt, ok, rt, mt⟩ := path_return (route p) v pv
  have hle := stepsTo_le (route p)
  refine ⟨t, _, _, ?_, ?_, (st.trans stv).trans stt, ⟨?_, ?_, ?_⟩, ok, ?_⟩
  · omega
  · omega
  · rw [pt, rv .x1 (by decide), ra]
  · exact (ru.trans (c := .x3 :: .x4 :: allClob) rv (by decide) (by decide)).trans rt (fun _ h => h) (by decide)
  · exact (mu.trans mv).trans (fun a _ => mt a)
  · exact fun j hj => keep_slot (slots j hj) hj (fun a _ => mt a)

end ShrincsGolfCandidate.S2769.Machine.Survive
