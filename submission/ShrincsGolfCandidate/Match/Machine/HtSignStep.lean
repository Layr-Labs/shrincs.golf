-- Modified 2026-12-22 (Yukon, P6c: shared Starts/PRF/desc/packet/strip/pack/memcpy routines; prepareCode[182..271] relocated into freed holes; ours): `Row.go` uses `jal x30, Starts.pc (layer l)` (dropping `Row.exit`/`Layout.back`); `ftsInit` calls `ubStoreSub` @ `0x13e0`, freeing 9w `prepSyn0` @ `0x4c90`; `prepB2[10]` retargeted to `0x42bc` (`Lz.bR1`); `HolesAt` exposes `pSyn0` (`0x4c90`) and `pSyn1` (`0x4c38`).
-- Modified 2026-12-22 (Yukon, P6a / S-MERKLE-HASH + S-ROUTE-WALK-CHILD + S-C18-WALK-POST + S-MOD91: shared Merkle hash, child-pair calc, C18/Select batchBuild hoist, caller prep, and mod91; prepareCode tail relocated into freed holes; ours): `hole0` (`0x4a64`, 83w) holds `ownerMain` (44w) + `childPairSub` (25w @ `0x4b14`) + `prepB2` (14w @ `0x4b78`); `hole1` (`0x4d1c`, 22w) holds `ownerEx` + `ownerMid2` + 3w `twinsTest` (`0x4d68`); `hole23` (`0x5164`, 19w) holds `prepRawLoop` + `ownerBMID1` (`0x519c`) + `nop`.
-- Modified 2026-12-21 (Yukon, P5f / S-ROW-STAGE harvest: Row.body 110w holes filled with remaining ownerCode and prepareCode tail; ours): `Carry.code 0` slid to `0x51b0`; `hole0` (0x4a64, 83w), `hole1` spare (0x4d54, 8w), and `hole23` (0x5164, 19w) hold relocated `ownerMain`, `prepBodyD`, `prepLCall`, `ownerHoleB1`, `ownerMid2`, `twinsTest`, `prepRawLoop`, `twinsBonext`, and `twinsBgindex`.
-- Modified 2026-12-21 (Yukon, P5b / S-ROW-STAGE: shared Store.stage lookup/fresh and Carry code inside Row.body; ours)
-- Modified 2026-12-21 (Yukon, P2: S4a + S4b + F+ Carry.index + bEX-IN-HOLE1 @ 0x4d1c; idea S4a/S4b: RKursatV submission 89350212, F+/bEX-IN-HOLE1: ours): Row.exit/go adapted for 15-word Starts drivers; ownerCode epilogue `ownerEx` (14w) placed in `hole1` at 0x4d1c..0x4d54.
-- Modified 2026-12-21 (Yukon, P2b / S4b: shared stage-row runs R/S/D/A; setup and carryCode moved into Row.body; idea: RKursatV, submission 89350212)
-- Yukon, C18: the signer's fallback calls the lazy walk's pieces (idea: RKursatV, submission 979dcf0d, change 18); the signer relinked -368 B (ours)
-- Modified 2026-12-20 (Yukon, R3B: site 1's unrolled init calls the shared init; the shared init's stores as a loop; the signer relinked -116 B; ours)
-- Modified 2026-12-20 (Yukon, R3A: dead/no-op words removed (C: decoder words 51..57; parent; D) and the signer relinked -72 B; ours)
-- Modified 2026-12-20 (Yukon, F1: signer fallback cut 1, the signer's schedule becomes a copy of the keygen's `scheduleK` (K schedule proofs restored from our U2 tree; xori fold in the copy, xori idea: gunjoh001, submission 9261ebb4) and the signer is relinked -180 B; ours)
-- Modified 2026-12-20 (Yukon, XO: the signer's slot pair `xori x7,x7,4; add x6,x6,x7` becomes `xori x6,x28,4` at its 6 sites (SrRead.indexCode 14 -> 13 words) and the signer is relinked; idea: gunjoh001, submission 9261ebb4 (peephole), relink ours)
-- Modified 2026-12-19 (Yukon, SR: mechanical signer relink, 3 dead nop words dropped from the signer image and every jump and code address across them re-encoded; ours)
-- Modified 2026-12-19 (Yukon, R-s2: the signer's rank words 9..20 move into the top copy's spare words at 0x31dc; idea: Yukon K5, layout survey: unit W): attempt reserve 732.
-- Modified 2026-12-17 by ty-perbole. Relocate PR 1007’s scanRankCode into PR 1008’s signer padding.
-- Modified 2026-12-16. Share layer setup and embed the signer startup after the third layer.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Adjust address loads to the shared data layout. Relocate absolute addresses for shared width-43 tables. Reassemble both halves of the relocated address. Link the signer to its shorter NTT section. Use the shortened NTT section size. Adjust the address materialized with LUI and ADDI.
import ShrincsGolfCandidate.Match.Machine.SparsePad
import ShrincsGolfCandidate.Match.Machine.RvsCarry

namespace ShrincsGolfCandidate.S2769.Machine.HtS
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Machine.MemPreds
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

abbrev lfN (l lf : Nat) : Nat := 2 ^ (htHeight l - shallow l lf) + leafIdx l lf

def walk : Nat → List Bool → Nat
  | i, [] => i
  | i, b :: bs => walk (2 * i + b.toNat) bs
def Ends : Tr → List Bool → Bool
  | .tip _, bs => bs.isEmpty
  | .join _ _ _ _, [] => false
  | .join _ _ a c, b :: bs => Ends (if b then c else a) bs

theorem walk_div (bs : List Bool) : ∀ i, walk i bs / 2 ^ bs.length = i := by
  induction bs with
  | nil => intro i; simp [walk]
  | cons b bs ih =>
    intro i
    rw [walk, List.length_cons, Nat.pow_succ, ← Nat.div_div_eq_div_mul, ih]
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

theorem xor_one (i : Nat) : (2 * i) ^^^ 1 = 2 * i + 1 ∧ (2 * i + 1) ^^^ 1 = 2 * i := by
  constructor
  · rw [Nat.xor_one_of_even (even_two_mul i)]
  · rw [Nat.xor_one_of_odd (odd_two_mul_add_one i)]; rfl

structure PathAt (s : MachineState) (heap : Word) (e : Nat) (n : Nat) (o : List Node × Nat) : Prop where
  len : o.1.length = n
  mer : ∀ x ∈ o.1, InMerkle x
  sib : ∀ j < n, NodeAt s (heap + BitVec.ofNat 64 (32 * (e / 2 ^ j ^^^ 1))) (o.1.getD j 0)
  non : s.getMem (heap + BitVec.ofNat 64 (32 * e + 24)) = BitVec.ofNat 64 o.2

theorem fit_val : ∀ {tr : Tr} {x : VT}, Fit tr x → InMerkle x.val
  | .tip _, .low _ _ _, h => h.1
  | .join _ _ _ _, .up _ _ _ _, h => h.1

theorem vt_val {s : MachineState} {heap : Word} {i : Nat} : ∀ {x : VT}, VTAt s heap x i → NodeAt s (heap + BitVec.ofNat 64 (32 * i)) x.val
  | .low _ _ _, h => h.1
  | .up _ _ _ _, h => h.1

theorem PathAt.snoc {s : MachineState} {heap : Word} {i : Nat} {b : Bool} {bs : List Bool} {o : List Node × Nat} {v : Node}
    (h : PathAt s heap (walk (2 * i + b.toNat) bs) bs.length o) (hv : NodeAt s (heap + BitVec.ofNat 64 (32 * (2 * i + (!b).toNat))) v) (hk : InMerkle v) :
    PathAt s heap (walk i (b :: bs)) (b :: bs).length (o.1 ++ [v], o.2) := by
  refine ⟨by simp [h.len], fun x hx => ?_, fun j hj => ?_, h.non⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact h.mer x hx
    · rw [List.mem_singleton.1 hx]; exact hk
  rw [List.length_cons] at hj
  rcases Nat.lt_or_ge j bs.length with hj' | hj'
  · rw [List.getD_append _ _ _ _ (by rw [h.len]; exact hj')]; exact h.sib j hj'
  · obtain rfl : j = bs.length := by omega
    rw [walk, walk_div, List.getD_append_right _ _ _ _ (by rw [h.len]), h.len, Nat.sub_self, List.getD_cons_zero]
    have := xor_one i
    cases b
    · rw [Bool.toNat_false, Nat.add_zero, this.1]; exact hv
    · rw [Bool.toNat_true, this.2]; exact hv

theorem path_at {s : MachineState} {heap : Word} : ∀ (x : VT) (tr : Tr) (i : Nat) (bs : List Bool), Fit tr x → Ends tr bs = true → VTAt s heap x i →
    PathAt s heap (walk i bs) bs.length (x.path bs)
  | .low v n _, .tip r, i, [], _, _, h => ⟨rfl, fun x hx => absurd hx List.not_mem_nil, fun j hj => absurd hj (Nat.not_lt_zero j), h.2⟩
  | .low v n _, .tip r, i, b :: bs, _, he, _ => by simp [Ends] at he
  | .low v n _, .join _ _ _ _, i, bs, hf, _, _ => hf.elim
  | .up v x y _, .tip r, i, bs, hf, _, _ => hf.elim
  | .up v x y _, .join _ _ a c, i, [], _, he, _ => by simp [Ends] at he
  | .up v x y _, .join _ _ a c, i, false :: bs, hf, he, h => PathAt.snoc (path_at x a (2 * i) bs hf.2.1 he h.2.1) (vt_val h.2.2) (fit_val hf.2.2)
  | .up v x y _, .join _ _ a c, i, true :: bs, hf, he, h => PathAt.snoc (path_at y c (2 * i + 1) bs hf.2.2 he h.2.2) (vt_val h.2.1) (fit_val hf.2.1)

theorem open_at {s : MachineState} {heap : Word} {tr : Tr} {p : VT × VT} {bs : List Bool} (h : PairAt s heap tr p) (he : Ends tr bs = true) (hb : bs ≠ []) :
    PathAt s heap (walk 1 bs) bs.length (openPair p bs) := by
  obtain ⟨hf, h1, h2⟩ := h
  cases tr with
  | tip r => exact hf.elim
  | join _ _ a c =>
    match bs, hb, he with
    | false :: bs, _, he => exact PathAt.snoc (i := 1) (b := false) (path_at p.1 a 2 bs hf.1 he h1) (vt_val h2) (fit_val hf.2)
    | true :: bs, _, he => exact PathAt.snoc (i := 1) (b := true) (path_at p.2 c 3 bs hf.2 he h2) (vt_val h1) (fit_val hf.1)

theorem route_ok : ∀ l < 4, ∀ lf < htN l, Ends (htShape l) (leafRoute l lf) = true ∧ walk 1 (leafRoute l lf) = lfN l lf ∧ (leafRoute l lf).length = pathLen l lf := by
  have blocks : ∀ l < 4, ∀ i < 8, ∀ j < min 128 (htN l - 128 * i),
      let lf := 128 * i + j
      Ends (htShape l) (leafRoute l lf) = true ∧ walk 1 (leafRoute l lf) = lfN l lf ∧
        (leafRoute l lf).length = pathLen l lf := by
    intro l hl i hi
    interval_cases l <;> interval_cases i <;> decide +kernel
  intro l hl lf hf
  have hn : ∀ k < 4, htN k ≤ 1024 := by decide
  have := hn l hl
  have h := blocks l hl (lf / 128) (by omega) (lf % 128) (by omega)
  rwa [Nat.div_add_mod] at h

theorem leaf_bound (p : HTPos) {l : Nat} (hl : l < 4) : p.leafAt l < htN l := by
  interval_cases l
  · exact p.lf0.isLt
  · exact p.lf1.isLt
  · exact p.lf2.isLt
  · exact p.lf3.isLt

theorem sibling_mem {l : Nat} {s : MachineState} {heap : Word} {q : VT × VT}
    (p : HTPos) (hl : l < 4) (h : PairAt s heap (htShape l) q) :
    NodeAt s (heap + BitVec.ofNat 64 (32 * (lfN l (p.leafAt l) ^^^ 1))) (sibling p l q) ∧
    InMerkle (sibling p l q) := by
  have hlf := leaf_bound p hl
  obtain ⟨he,hw,len⟩ := route_ok l hl _ hlf
  have pos : 0 < (leafRoute l (p.leafAt l)).length := by
    rw [len,pathLen]; have : 9 ≤ htHeight l := by interval_cases l <;> decide
    unfold shallow; split <;> omega
  have H := open_at h he (by rintro e; simp [e] at pos)
  rw [hw] at H
  refine ⟨by simpa only [sibling,authPath,pow_zero,Nat.div_one] using H.sib 0 pos, H.mer _ ?_⟩
  unfold sibling authPath
  rw [List.getD_eq_getElem _ _ (by rw [H.len]; exact pos)]
  exact List.getElem_mem _
end ShrincsGolfCandidate.S2769.Machine.HtS

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Carry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (nodeLo0 nodeLo1 Node)
open Ntt.Pass (w)
open HtS (lfN)
open Fold91 (split_code)
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

/-- Yukon R3A: parent 0 has no `addi x10,x10,0`, parent 3 no `addi x10,x10,0; nop` (both no-ops). -/
def parent (l : Fin 4) : List (BitVec 32) :=
  ![[0x0001a2b7,0x0542b423,0x00020537,0x40aa0533],
    [0x0001a2b7,0x0542b823,0x00018537,0x10050513,0x40aa0533],
    [0x0001a2b7,0x0542bc23,0x00008537,0x20050513,0x40aa0533],
    [0x0001a2b7,0x0742b023,0x00020537]] l

def plen (l : Fin 4) : Nat := ![4,5,5,3] l
def clen (l : Fin 4) : Nat := ![8,17,8,15] l

theorem parent_length (l : Fin 4) : (parent l).length = plen l := by fin_cases l <;> rfl

shrincs_block parent0 := symRun {} (parent 0) 0x1000#64 4
shrincs_block parent1 := symRun {} (parent 1) 0x1000#64 5
shrincs_block parent2 := symRun {} (parent 2) 0x1000#64 5
shrincs_block parent3 := symRun {} (parent 3) 0x1000#64 3

def coreBody : List (BitVec 32) :=
  [0x00730333#32,0x00134313#32,0x00531313#32,0x00650533#32,0x00053683#32,0x00853703#32]
def carryCore : List (BitVec 32) := coreBody ++ [0x00028067#32]
theorem carryCore_length : carryCore.length = 7 := rfl

def c02Pre : List (BitVec 32) := [0x20033393#32,0x00939393#32]
def c02Const : List (BitVec 32) := [0x0000b337#32,0x7e030313#32,0x000053b7#32,0x94038393#32]
def carry02 : List (BitVec 32) := c02Pre ++ ([0xfddff2ef#32] ++ (c02Const ++ [0x23c0006f#32]))
theorem carry02_length : carry02.length = 8 := rfl

def idxLoad02 (l : Fin 4) : List (BitVec 32) :=
  if l.val = 0 then [0x000012b7#32,0x0e82b303#32] else [0x000012b7#32,0x0f82b303#32]
def idxPre13 (l : Fin 4) : List (BitVec 32) :=
  if l.val = 1 then [0x000012b7#32,0x0f02b303#32,0x3c033393#32,0x3e000293#32,0x025383b3#32,0x02038393#32]
  else [0x000012b7#32,0x1002b303#32,0x13833393#32,0x19c00293#32,0x025383b3#32,0x06438393#32]
def const13 (l : Fin 4) : List (BitVec 32) :=
  if l.val = 1 then [0x0000e337#32,0xdb730313#32,0x0000a3b7#32,0x0fe38393#32]
  else [0x0000d337#32,0x76330313#32,0x0000a3b7#32,0x30138393#32]

shrincs_block coreB := symRun {} coreBody 0x1000#64 6
shrincs_block c02PreB := symRun {} c02Pre 0x1000#64 2
shrincs_block c02ConstB := symRun {} c02Const 0x1000#64 4
shrincs_block idxLoad0 := symRun {} [0x000012b7#32,0x0e82b303#32] 0x1000#64 2
shrincs_block idxLoad2 := symRun {} [0x000012b7#32,0x0f82b303#32] 0x1000#64 2
shrincs_block idxPre1 := symRun {} (idxPre13 1) 0x1000#64 6
shrincs_block idxPre3 := symRun {} (idxPre13 3) 0x1000#64 6
shrincs_block const1B := symRun {} (const13 1) 0x1000#64 4
shrincs_block const3B := symRun {} (const13 3) 0x1000#64 4

def save : List (BitVec 32) := [0x0001a2b7,0x02e2bc23]
shrincs_block saveBlock := symRun {} save 0x1000#64 2

def tailCode : List (BitVec 32) := Sr.residueCode ++ (save ++ [0x00008067#32])
theorem tailCode_length : tailCode.length = 8 := rfl

def codeStart (l : Fin 4) : Word := ![0x51b0,0x48a8,0x4838,0x47ac] l
def kbound (l : Fin 4) : Nat := ![31,32,31,30] l
def cbound (l : Fin 4) : Nat := ![43,47,43,45] l

def code (l : Fin 4) : List (BitVec 32) :=
  match l with
  | 0 => parent 0 ++ (idxLoad02 0 ++ ([0xf90ff0ef#32] ++ [0x0040006f#32]))
  | 1 => parent 1 ++ (idxPre13 1 ++ ([0x068002ef#32] ++ (const13 1 ++ [0x2c8000ef#32])))
  | 2 => parent 2 ++ (idxLoad02 2 ++ [0x104000ef#32])
  | 3 => parent 3 ++ (idxPre13 3 ++ ([0x16c002ef#32] ++ (const13 3 ++ [0x3cc000ef#32])))

def slot (l : Fin 4) := w (0x1a048+8*l.val)
def base (l : Fin 4) (i : Nat) := if l.val = 3 then 0x20000 else Retry.heap l i

variable {l : Fin 4} {im : Image} {pc : Word} {s t : MachineState} {gd : GoodDigest}
    {i : Nat} {q : VT × VT}

theorem address (l : Fin 4) (lf : Nat) (hl : lf < htN l) :
    let offset : Word := w (2^htHeight l - htN l)
    let ix := w lf + ((if (w lf).ult (w (htDeep l)) then 1#64 else 0#64) * w (htN l) + offset)
    ((ix ^^^ 1#64) <<< 5) = w (32 * (lfN l lf ^^^ 1)) := by
  have cap : htN l ≤ 1024 ∧ htDeep l ≤ 1024 ∧ 2^htHeight l ≤ 1024 := by fin_cases l <;> decide
  dsimp only
  have ix : w lf + ((if (w lf).ult (w (htDeep l)) then 1#64 else 0#64) * w (htN l) +
      w (2^htHeight l - htN l)) = w (lfN l lf) := by
    rw [BitVec.ult,show (w lf).toNat = lf from bv_ofNat_toNat_of_lt (by omega),
      show (w (htDeep l)).toNat = htDeep l from bv_ofNat_toNat_of_lt (by omega)]
    simp only [decide_eq_true_eq]
    by_cases h : lf < htDeep l
    · rw [if_pos h,BitVec.one_mul,w,w,w,w,bv_ofNat_add,bv_ofNat_add]
      congr 1
      unfold lfN shallow leafIdx
      rw [if_neg (by omega),if_neg (by omega)]
      fin_cases l <;> simp [htHeight,htN] <;> omega
    · rw [if_neg h,BitVec.zero_mul,BitVec.zero_add,w,w,w,bv_ofNat_add]
      congr 1
      unfold lfN shallow leafIdx
      rw [if_pos (by omega),if_pos (by omega)]
      fin_cases l <;> simp [htHeight,htN,htDeep] at * <;> omega
  rw [ix]
  have lt : lfN l lf < 2048 := by
    unfold lfN shallow leafIdx
    split <;> fin_cases l <;> simp [htHeight,htN,htDeep] at * <;> omega
  apply BitVec.eq_of_toNat_eq
  simp only [w,BitVec.toNat_shiftLeft,BitVec.toNat_xor,bv_ofNat_toNat_of_lt (by omega : lfN l lf < 2^64),
    show (1#64).toNat = 1 from rfl, Nat.shiftLeft_eq,BitVec.toNat_ofNat]
  omega

theorem parent_run (hc : CodeAt im pc (parent l)) (hp : s.pc = pc)
    (hi : i < 26) (key : l.val ≠ 3 → s.getReg .x20 = w (Retry.recordAt l i)) :
    ∃ t, Steps im s (plen l) (plen l) t ∧ t.pc = pc+w (4*plen l) ∧ t.getReg .x10 = w (base l i) ∧
      t.getMem (slot l) = s.getReg .x20 ∧ ∀ a, a ≠ slot l → t.getMem a = s.getMem a := by
  have sub (ne : l.val ≠ 3) : s.getReg .x20 - w (Retry.recordAt l 0 - Retry.heap l 0) =
      w (base l i) := by
    rw [key ne,base,if_neg ne,w,w,w]
    unfold Retry.recordAt Retry.heap Retry.base SFit.retry
    rw [bv_ofNat_sub (by split_ifs <;> omega) (by omega)]
    congr 1
    split_ifs <;> omega
  simp only [BitVec.sub_eq_add_neg] at sub
  fin_cases l
  · exact ⟨_,symRun_reloc parent0 rfl hc s hp (by simp only [Result.obligs,parent0.res,Oblig.all]),
      bv_reloc_pc0 pc 16,sub (by decide),rfl,fun a h => by
        simp [SymState.toState_getMem,parent0.res,memEval,Addr.eval,E.eval,show a ≠ 0x1a048#64 from h]⟩
  · exact ⟨_,symRun_reloc parent1 rfl hc s hp (by simp only [Result.obligs,parent1.res,Oblig.all]),
      bv_reloc_pc0 pc 20,sub (by decide),rfl,fun a h => by
        simp [SymState.toState_getMem,parent1.res,memEval,Addr.eval,E.eval,show a ≠ 0x1a050#64 from h]⟩
  · exact ⟨_,symRun_reloc parent2 rfl hc s hp (by simp only [Result.obligs,parent2.res,Oblig.all]),
      bv_reloc_pc0 pc 20,sub (by decide),rfl,fun a h => by
        simp [SymState.toState_getMem,parent2.res,memEval,Addr.eval,E.eval,show a ≠ 0x1a058#64 from h]⟩
  · exact ⟨_,symRun_reloc parent3 rfl hc s hp (by simp only [Result.obligs,parent3.res,Oblig.all]),
      bv_reloc_pc0 pc 12,rfl,rfl,fun a h => by
        simp [SymState.toState_getMem,parent3.res,memEval,Addr.eval,E.eval,show a ≠ 0x1a060#64 from h]⟩

def addr (l : Fin 4) (i lf : Nat) := w (base l i) + w (32 * (lfN l lf ^^^ 1))

theorem room (l : Fin 4) {i lf : Nat} (hi : i < 26) (hl : lf < htN l) :
    let a := base l i + 32 * (lfN l lf ^^^ 1)
    0x20000 ≤ a ∧ a+16 ≤ MEMORY_BYTES ∧ a % 8 = 0 := by
  have lt : lfN l lf < 2048 := by
    unfold lfN shallow leafIdx
    split <;> fin_cases l <;> simp [htHeight,htN,htDeep] at * <;> omega
  have x := Nat.xor_lt_two_pow (n := 11) lt (by decide : 1 < 2^11)
  dsimp only
  unfold base Retry.heap Retry.base SFit.retry MEMORY_BYTES
  split_ifs <;> omega

theorem core_run (hc : CodeAt im 0x493c carryCore) (hp : s.pc = 0x493c)
    {lf : Nat} (hi : i < 26) (hl : lf < htN l)
    (hptr : s.getReg .x10 + (((s.getReg .x6 + s.getReg .x7) ^^^ 1#64) <<< 5) = addr l i lf)
    {v : Node} (lo : s.getMem (addr l i lf) = nodeLo0 v)
    (high : s.getMem (addr l i lf+8) = nodeLo1 v) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = s.getReg .x5 &&& ~~~1#64 ∧
      t.getReg .x1 = s.getReg .x1 ∧ t.getReg .x13 = nodeLo0 v ∧
      t.getReg .x14 = nodeLo1 v ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨cB,cRet⟩ := split_code hc
  change CodeAt im 0x4954 [0x00028067#32] at cRet
  have ok : accessValid (addr l i lf) 8 = true ∧ accessValid (addr l i lf + 8) 8 = true := by
    have := room l hi hl
    rw [addr,w,w,bv_ofNat_add,show (8 : Word) = w 8 from rfl,w,bv_ofNat_add]
    constructor <;> apply accessValid_of_align8 <;> omega
  have sB := symRun_reloc coreB rfl cB s hp (by
    simp only [Result.obligs,coreB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,BitVec.add_zero,
      show (5#64).toNat % 64 = 5 from rfl]
    rw [hptr]; exact ok.symm)
  let u := coreB.res.st.toState s (coreB.res.pc.eval s + (0x493c#64 - 0x1000#64))
  have fetchRet : fetch im u = some (.base (.JALR .x0 .x5 0#12)) :=
    (CodeAt.fetch_at cRet 0 0x00028067#32 rfl u rfl).trans rfl
  have stepRet : Steps im u 1 1 (u.setPC (s.getReg .x5 &&& ~~~1#64)) := by
    refine Steps.step fetchRet ?_ (Steps.refl _)
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,signExtend12,
      show u.getReg .x5 = s.getReg .x5 from rfl]
  refine ⟨_,sB.trans stepRet,rfl,rfl,?_,?_,fun _ => rfl⟩
  · simp only [u,MachineState.getReg_setPC,SymState.toState_getReg,coreB.res,RegFile.get,E.eval,
      BinOp.eval,show (5#64).toNat % 64 = 5 from rfl]; rw [hptr]; exact lo
  · simp only [u,MachineState.getReg_setPC,SymState.toState_getReg,coreB.res,RegFile.get,E.eval,
      BinOp.eval,show (5#64).toNat % 64 = 5 from rfl]; rw [hptr]; exact high

theorem save_run (hc : CodeAt im pc save) (hp : s.pc = pc) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = pc+8 ∧ t.getReg .x5 = 0x1a000 ∧ t.getReg .x1 = s.getReg .x1 ∧
      t.getMem 0x1a038 = s.getReg .x14 ∧ ∀ a, a ≠ 0x1a038 → t.getMem a = s.getMem a := by
  exact ⟨_,symRun_reloc saveBlock rfl hc s hp (by simp only [Result.obligs,saveBlock.res,Oblig.all]),
    bv_reloc_pc0 pc 8,rfl,rfl,rfl,fun a h => by
      simp [SymState.toState_getMem,saveBlock.res,memEval,Addr.eval,E.eval,show a ≠ 0x1a038#64 from h]⟩

theorem length (l : Fin 4) : (code l).length = clen l := by fin_cases l <;> rfl

def endPC (l : Fin 4) : Word := if l.val = 0 then 0x51d0 else codeStart l + w (4*clen l)

theorem tail_finish (htail : CodeAt im 0x4bb0 tailCode) (hp : s.pc = 0x4bb0)
    {retPC : Word} (ra : s.getReg .x1 &&& ~~~1#64 = retPC)
    {v : Node} (hv : InMerkle v)
    (lo : s.getReg .x13 = nodeLo0 v) (high : s.getReg .x14 = nodeLo1 v)
    (hd : (s.getReg .x6).toNat = htCarryT l) (hk : (s.getReg .x7).toNat = 2^64 % htCarryT l) :
    ∃ t, Steps im s 8 20 t ∧ t.pc = retPC ∧ t.getReg .x5 = 0x1a000 ∧
      t.getMem 0x1a038 = w (auth0Strip l v).2 ∧ ∀ a, a ≠ 0x1a038 → t.getMem a = s.getMem a := by
  obtain ⟨rd,r'⟩ := split_code htail
  change CodeAt im (0x4bb0#64+20) _ at r'
  obtain ⟨sv,retAt⟩ := split_code r'
  change CodeAt im (0x4bb0#64+20+8) [0x00008067#32] at retAt
  have cap : 0 < htCarryT l ∧ htCarryT l ≤ 2^20 := by fin_cases l <;> decide
  obtain ⟨d,cd,pd,val,rdReg,md⟩ := Sr.residue_run rd s hp _ _ cap.1 cap.2 (.inl hv) lo high hd hk
  obtain ⟨e,de,pe,x5,rx1,carry,me⟩ := save_run sv pd
  have retStep := Steps.of_ret retAt 0 rfl e (by simpa using pe)
  have back : e.getReg .x1 &&& ~~~1#64 = retPC := by
    rw [rx1,rdReg .x1 (by decide)]; exact ra
  rw [back] at retStep
  refine ⟨_,(cd.trans de).trans retStep,rfl,x5,?_,fun x hx => (me x hx).trans (md x)⟩
  rw [show (e.setPC retPC).getMem 0x1a038 = e.getMem 0x1a038 from rfl,carry,← BitVec.toNat_inj,val,w,
    show (auth0Strip l v).2 = v.toNat % htCarryT l from rfl,
    bv_ofNat_toNat_of_lt (lt_of_lt_of_le (Nat.mod_lt _ cap.1) (by omega))]

theorem run (hcore : CodeAt im 0x493c carryCore) (h02 : CodeAt im 0x4958 carry02)
    (htail : CodeAt im 0x4bb0 tailCode) (place : pc = codeStart l)
    (hc : CodeAt im pc (code l)) (hp : s.pc = pc)
    (hi : i < 26) (key : l.val ≠ 3 → s.getReg .x20 = w (Retry.recordAt l i))
    (pair : PairAt s (w (base l i)) (htShape l) q) (dg : DigMem s gd) :
    ∃ t k c, k ≤ kbound l ∧ c ≤ cbound l ∧ Steps im s k c t ∧ t.pc = endPC l ∧
      t.getReg .x5 = 0x1a000 ∧
      t.getMem 0x1a038 = w (auth0Strip l (sibling gd.pos l q)).2 ∧
      t.getMem (slot l) = s.getReg .x20 ∧
      ∀ a, a ≠ 0x1a038 → a ≠ slot l → t.getMem a = s.getMem a := by
  have lf := HtS.leaf_bound gd.pos l.isLt
  obtain ⟨sib,hv⟩ := HtS.sibling_mem gd.pos l.isLt pair
  have sep := room l hi lf
  have slotBound : 0x1a048 ≤ (slot l).toNat ∧ (slot l).toNat ≤ 0x1a060 := by
    fin_cases l <;> decide
  have away (k : Nat) (hk : k ≤ 8) :
      addr l i (gd.pos.leafAt l) + w k ≠ slot l := by
    unfold addr w
    unfold Ne
    rw [bv_ofNat_add,bv_ofNat_add,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt
      (by unfold MEMORY_BYTES at sep; omega)]
    omega
  have sh9 (p : Prop) [Decidable p] :
      ((if p then 1#64 else 0#64) * 512#64 : Word) = (if p then 1#64 else 0#64) <<< 9 := by
    by_cases hp' : p <;> simp [hp']
  have addrEq := address l (gd.pos.leafAt l) lf
  obtain ⟨c02PreAt,r02⟩ := split_code h02
  change CodeAt im 0x4960 _ at r02
  obtain ⟨c02Call,r02⟩ := split_code r02
  change CodeAt im 0x4964 _ at r02
  obtain ⟨c02ConstAt,c02Jump⟩ := split_code r02
  change CodeAt im 0x4974 [0x23c0006f#32] at c02Jump
  fin_cases l
  · rw [place] at hc hp
    obtain ⟨pAt,r⟩ := split_code hc
    change CodeAt im 0x51c0 _ at r
    obtain ⟨ldAt,r⟩ := split_code r
    change CodeAt im 0x51c8 _ at r
    obtain ⟨callAt,endJ⟩ := split_code r
    change CodeAt im 0x51cc [0x0040006f#32] at endJ
    obtain ⟨a,sa,pa,ptr,spill,ma⟩ := parent_run (l := 0) pAt hp hi key
    have sa_ld := symRun_reloc idxLoad0 rfl ldAt a pa (by simp only [Result.obligs,idxLoad0.res,Oblig.all])
    let b := idxLoad0.res.st.toState a (idxLoad0.res.pc.eval a + (0x51c0#64 - 0x1000#64))
    have pb : b.pc = 0x51c8 := rfl
    have b6 : b.getReg .x6 = w (gd.pos.leafAt 0) :=
      (show b.getReg .x6 = a.getMem 0x10e8 from rfl).trans ((ma 0x10e8 (by decide)).trans (dg.leaf 0 (by decide)))
    have fetch02 : fetch im b = some (.base (.JAL .x1 0x1ff790)) :=
      (CodeAt.fetch_at callAt 0 0xf90ff0ef#32 rfl b pb).trans rfl
    let b1 := (b.setReg .x1 0x51cc).setPC 0x4958
    have j02 : Steps im b 1 1 b1 := by
      refine Steps.step fetch02 ?_ (Steps.refl _)
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,pb,b1]
      rw [if_pos trivial, show (0x51c8 : Word) + 4 = 0x51cc from rfl, show (0x51c8 : Word) + signExtend21 0x1ff790 = 0x4958 from rfl]
    have sPre := symRun_reloc c02PreB rfl c02PreAt b1 rfl trivial
    let b2 := c02PreB.res.st.toState b1 (c02PreB.res.pc.eval b1 + (0x4958#64 - 0x1000#64))
    have pb2 : b2.pc = 0x4960 := rfl
    have fetchC : fetch im b2 = some (.base (.JAL .x5 0x1fffdc)) :=
      (CodeAt.fetch_at c02Call 0 0xfddff2ef#32 rfl b2 pb2).trans rfl
    let b3 := (b2.setReg .x5 0x4964).setPC 0x493c
    have jC : Steps im b2 1 1 b3 := by
      refine Steps.step fetchC ?_ (Steps.refl _)
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,pb2,b3]
      rw [if_pos trivial, show (0x4960 : Word) + 4 = 0x4964 from rfl, show (0x4960 : Word) + signExtend21 0x1fffdc = 0x493c from rfl]
    have hptr : b3.getReg .x10 + (((b3.getReg .x6 + b3.getReg .x7) ^^^ 1#64) <<< 5) =
        addr 0 i (gd.pos.leafAt 0) := by
      have h10 : b3.getReg .x10 = a.getReg .x10 := rfl
      have h6 : b3.getReg .x6 = b.getReg .x6 := rfl
      have h7 : b3.getReg .x7 = (if (b.getReg .x6).ult 512#64 then 1#64 else 0#64) <<< 9 := rfl
      rw [h10,h6,h7,ptr,b6,← sh9]
      have h512n : (512#64 : Word) = w (htN 0) := rfl
      have h512d : (512#64 : Word) = w (htDeep 0) := rfl
      rw [show ((if (w (gd.pos.leafAt 0)).ult 512#64 then 1#64 else 0#64) * 512#64 : Word) =
          (if (w (gd.pos.leafAt 0)).ult (w (htDeep 0)) then 1#64 else 0#64) * w (htN 0) + w (2^htHeight 0 - htN 0) by
        rw [← h512d, ← h512n, show w (2^htHeight 0 - htN 0) = 0#64 from rfl, BitVec.add_zero]]
      exact congrArg (w (base 0 i) + ·) addrEq
    obtain ⟨c,sc,pc',cx1,lo,high,mc⟩ := core_run (l := 0) hcore rfl hi lf hptr
      ((ma _ (by simpa using away 0 (by decide))).trans sib.1)
      ((ma _ (away 8 le_rfl)).trans sib.2.1)
    have pc'' : c.pc = 0x4964 := by
      rw [pc']; dsimp only [b3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x5 ≠ Reg.x0)]; rfl
    have sConst := symRun_reloc c02ConstB rfl c02ConstAt c pc'' trivial
    let d := c02ConstB.res.st.toState c (c02ConstB.res.pc.eval c + (0x4964#64 - 0x1000#64))
    have jTail := Sr.UO.Retry.jump c02Jump 0x23c rfl (show d.pc = 0x4974 from rfl)
    let d1 := d.setPC 0x4bb0
    rw [show (0x4974 : Word) + signExtend21 0x23c = 0x4bb0 from rfl] at jTail
    change Steps im d 1 1 d1 at jTail
    obtain ⟨e,se,pe,ex5,ecarry,me⟩ := tail_finish (l := 0) (s := d1) htail rfl
      (by change c.getReg .x1 &&& ~~~1#64 = 0x51cc; rw [cx1]; dsimp only [b3]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          change b1.getReg .x1 &&& ~~~1#64 = 0x51cc; dsimp only [b1]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x1 ≠ Reg.x0)]; rfl) hv lo high
      (by simp only [d1,d,MachineState.getReg_setPC,SymState.toState_getReg,c02ConstB.res,RegFile.get,E.eval]; decide)
      (by simp only [d1,d,MachineState.getReg_setPC,SymState.toState_getReg,c02ConstB.res,RegFile.get,E.eval]; decide)
    have jEnd := Sr.UO.Retry.jump endJ 4 rfl pe
    rw [show (0x51cc : Word) + signExtend21 4 = endPC 0 from rfl] at jEnd
    refine ⟨_,_,_,by decide,by decide,
      (((((((sa.trans sa_ld).trans j02).trans sPre).trans jC).trans sc).trans sConst).trans jTail).trans se |>.trans jEnd,
      rfl,ex5,ecarry,(me _ (by decide)).trans ((mc _).trans spill),fun x hx hy => (me x hx).trans ((mc x).trans (ma x hy))⟩
  · rw [place] at hc hp
    obtain ⟨pAt,r⟩ := split_code hc
    change CodeAt im 0x48bc _ at r
    obtain ⟨preAt,r⟩ := split_code r
    change CodeAt im 0x48d4 _ at r
    obtain ⟨callC,r⟩ := split_code r
    change CodeAt im 0x48d8 _ at r
    obtain ⟨constAt,callT⟩ := split_code r
    change CodeAt im 0x48e8 [0x2c8000ef#32] at callT
    obtain ⟨a,sa,pa,ptr,spill,ma⟩ := parent_run (l := 1) pAt hp hi key
    have sPre := symRun_reloc idxPre1 rfl preAt a pa (by simp only [Result.obligs,idxPre1.res,Oblig.all])
    let b := idxPre1.res.st.toState a (idxPre1.res.pc.eval a + (0x48bc#64 - 0x1000#64))
    have pb : b.pc = 0x48d4 := rfl
    have fetchC : fetch im b = some (.base (.JAL .x5 0x68)) :=
      (CodeAt.fetch_at callC 0 0x068002ef#32 rfl b pb).trans rfl
    let b1 := (b.setReg .x5 0x48d8).setPC 0x493c
    have jC : Steps im b 1 1 b1 := by
      refine Steps.step fetchC ?_ (Steps.refl _)
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,pb,b1]
      rw [if_pos trivial, show (0x48d4 : Word) + 4 = 0x48d8 from rfl, show (0x48d4 : Word) + signExtend21 0x68 = 0x493c from rfl]
    have hptr : b1.getReg .x10 + (((b1.getReg .x6 + b1.getReg .x7) ^^^ 1#64) <<< 5) =
        addr 1 i (gd.pos.leafAt 1) := by
      have b6 : a.getMem 0x10f0 = w (gd.pos.leafAt 1) := (ma 0x10f0 (by decide)).trans (dg.leaf 1 (by decide))
      have h10 : b1.getReg .x10 = a.getReg .x10 := rfl
      have h6 : b1.getReg .x6 = a.getMem 0x10f0 := rfl
      have h7 : b1.getReg .x7 = (if (a.getMem 0x10f0).ult 960#64 then 1#64 else 0#64) * 992#64 + 32#64 := rfl
      rw [h10,h6,h7,ptr,b6]; exact congrArg (w (base 1 i) + ·) addrEq
    obtain ⟨c,sc,pc',_,lo,high,mc⟩ := core_run (l := 1) hcore rfl hi lf hptr
      ((ma _ (by simpa using away 0 (by decide))).trans sib.1)
      ((ma _ (away 8 le_rfl)).trans sib.2.1)
    have pc'' : c.pc = 0x48d8 := by
      rw [pc']; dsimp only [b1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x5 ≠ Reg.x0)]; rfl
    have sConst := symRun_reloc const1B rfl constAt c pc'' trivial
    let d := const1B.res.st.toState c (const1B.res.pc.eval c + (0x48d8#64 - 0x1000#64))
    have pd : d.pc = 0x48e8 := rfl
    have fetchT : fetch im d = some (.base (.JAL .x1 0x2c8)) :=
      (CodeAt.fetch_at callT 0 0x2c8000ef#32 rfl d pd).trans rfl
    let d1 := (d.setReg .x1 0x48ec).setPC 0x4bb0
    have jT : Steps im d 1 1 d1 := by
      refine Steps.step fetchT ?_ (Steps.refl _)
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,pd,d1]
      rw [if_pos trivial, show (0x48e8 : Word) + 4 = 0x48ec from rfl, show (0x48e8 : Word) + signExtend21 0x2c8 = 0x4bb0 from rfl]
    obtain ⟨e,se,pe,ex5,ecarry,me⟩ := tail_finish (l := 1) (s := d1) (retPC := 0x48ec) htail rfl
      (by dsimp only [d1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x1 ≠ Reg.x0)]; rfl) hv
      (by dsimp only [d1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact lo)
      (by dsimp only [d1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact high)
      (by dsimp only [d1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp only [d,SymState.toState_getReg,const1B.res,RegFile.get,E.eval]; decide)
      (by dsimp only [d1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp only [d,SymState.toState_getReg,const1B.res,RegFile.get,E.eval]; decide)
    refine ⟨_,_,_,by decide,by decide,(((((sa.trans sPre).trans jC).trans sc).trans sConst).trans jT).trans se,
      pe,ex5,ecarry,(me _ (by decide)).trans ((mc _).trans spill),fun x hx hy => (me x hx).trans ((mc x).trans (ma x hy))⟩
  · rw [place] at hc hp
    obtain ⟨pAt,r⟩ := split_code hc
    change CodeAt im 0x484c _ at r
    obtain ⟨ldAt,callAt⟩ := split_code r
    change CodeAt im 0x4854 [0x104000ef#32] at callAt
    obtain ⟨a,sa,pa,ptr,spill,ma⟩ := parent_run (l := 2) pAt hp hi key
    have sa_ld := symRun_reloc idxLoad2 rfl ldAt a pa (by simp only [Result.obligs,idxLoad2.res,Oblig.all])
    let b := idxLoad2.res.st.toState a (idxLoad2.res.pc.eval a + (0x484c#64 - 0x1000#64))
    have pb : b.pc = 0x4854 := rfl
    have b6 : b.getReg .x6 = w (gd.pos.leafAt 2) :=
      (show b.getReg .x6 = a.getMem 0x10f8 from rfl).trans ((ma 0x10f8 (by decide)).trans (dg.leaf 2 (by decide)))
    have fetch02 : fetch im b = some (.base (.JAL .x1 0x104)) :=
      (CodeAt.fetch_at callAt 0 0x104000ef#32 rfl b pb).trans rfl
    let b1 := (b.setReg .x1 0x4858).setPC 0x4958
    have j02 : Steps im b 1 1 b1 := by
      refine Steps.step fetch02 ?_ (Steps.refl _)
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,pb,b1]
      rw [if_pos trivial, show (0x4854 : Word) + 4 = 0x4858 from rfl, show (0x4854 : Word) + signExtend21 0x104 = 0x4958 from rfl]
    have sPre := symRun_reloc c02PreB rfl c02PreAt b1 rfl trivial
    let b2 := c02PreB.res.st.toState b1 (c02PreB.res.pc.eval b1 + (0x4958#64 - 0x1000#64))
    have pb2 : b2.pc = 0x4960 := rfl
    have fetchC : fetch im b2 = some (.base (.JAL .x5 0x1fffdc)) :=
      (CodeAt.fetch_at c02Call 0 0xfddff2ef#32 rfl b2 pb2).trans rfl
    let b3 := (b2.setReg .x5 0x4964).setPC 0x493c
    have jC : Steps im b2 1 1 b3 := by
      refine Steps.step fetchC ?_ (Steps.refl _)
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,pb2,b3]
      rw [if_pos trivial, show (0x4960 : Word) + 4 = 0x4964 from rfl, show (0x4960 : Word) + signExtend21 0x1fffdc = 0x493c from rfl]
    have hptr : b3.getReg .x10 + (((b3.getReg .x6 + b3.getReg .x7) ^^^ 1#64) <<< 5) =
        addr 2 i (gd.pos.leafAt 2) := by
      have h10 : b3.getReg .x10 = a.getReg .x10 := rfl
      have h6 : b3.getReg .x6 = b.getReg .x6 := rfl
      have h7 : b3.getReg .x7 = (if (b.getReg .x6).ult 512#64 then 1#64 else 0#64) <<< 9 := rfl
      rw [h10,h6,h7,ptr,b6,← sh9]
      have h512n : (512#64 : Word) = w (htN 2) := rfl
      have h512d : (512#64 : Word) = w (htDeep 2) := rfl
      rw [show ((if (w (gd.pos.leafAt 2)).ult 512#64 then 1#64 else 0#64) * 512#64 : Word) =
          (if (w (gd.pos.leafAt 2)).ult (w (htDeep 2)) then 1#64 else 0#64) * w (htN 2) + w (2^htHeight 2 - htN 2) by
        rw [← h512d, ← h512n, show w (2^htHeight 2 - htN 2) = 0#64 from rfl, BitVec.add_zero]]
      exact congrArg (w (base 2 i) + ·) addrEq
    obtain ⟨c,sc,pc',cx1,lo,high,mc⟩ := core_run (l := 2) hcore rfl hi lf hptr
      ((ma _ (by simpa using away 0 (by decide))).trans sib.1)
      ((ma _ (away 8 le_rfl)).trans sib.2.1)
    have pc'' : c.pc = 0x4964 := by
      rw [pc']; dsimp only [b3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x5 ≠ Reg.x0)]; rfl
    have sConst := symRun_reloc c02ConstB rfl c02ConstAt c pc'' trivial
    let d := c02ConstB.res.st.toState c (c02ConstB.res.pc.eval c + (0x4964#64 - 0x1000#64))
    have jTail := Sr.UO.Retry.jump c02Jump 0x23c rfl (show d.pc = 0x4974 from rfl)
    let d1 := d.setPC 0x4bb0
    rw [show (0x4974 : Word) + signExtend21 0x23c = 0x4bb0 from rfl] at jTail
    change Steps im d 1 1 d1 at jTail
    obtain ⟨e,se,pe,ex5,ecarry,me⟩ := tail_finish (l := 2) (s := d1) htail rfl
      (by change c.getReg .x1 &&& ~~~1#64 = 0x4858; rw [cx1]; dsimp only [b3]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          change b1.getReg .x1 &&& ~~~1#64 = 0x4858; dsimp only [b1]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x1 ≠ Reg.x0)]; rfl) hv lo high
      (by simp only [d1,d,MachineState.getReg_setPC,SymState.toState_getReg,c02ConstB.res,RegFile.get,E.eval]; decide)
      (by simp only [d1,d,MachineState.getReg_setPC,SymState.toState_getReg,c02ConstB.res,RegFile.get,E.eval]; decide)
    refine ⟨_,_,_,by decide,by decide,
      ((((((sa.trans sa_ld).trans j02).trans sPre).trans jC).trans sc).trans sConst).trans jTail |>.trans se,
      pe,ex5,ecarry,(me _ (by decide)).trans ((mc _).trans spill),fun x hx hy => (me x hx).trans ((mc x).trans (ma x hy))⟩
  · rw [place] at hc hp
    obtain ⟨pAt,r⟩ := split_code hc
    change CodeAt im 0x47b8 _ at r
    obtain ⟨preAt,r⟩ := split_code r
    change CodeAt im 0x47d0 _ at r
    obtain ⟨callC,r⟩ := split_code r
    change CodeAt im 0x47d4 _ at r
    obtain ⟨constAt,callT⟩ := split_code r
    change CodeAt im 0x47e4 [0x3cc000ef#32] at callT
    obtain ⟨a,sa,pa,ptr,spill,ma⟩ := parent_run (l := 3) pAt hp hi key
    have sPre := symRun_reloc idxPre3 rfl preAt a pa (by simp only [Result.obligs,idxPre3.res,Oblig.all])
    let b := idxPre3.res.st.toState a (idxPre3.res.pc.eval a + (0x47b8#64 - 0x1000#64))
    have pb : b.pc = 0x47d0 := rfl
    have fetchC : fetch im b = some (.base (.JAL .x5 0x16c)) :=
      (CodeAt.fetch_at callC 0 0x16c002ef#32 rfl b pb).trans rfl
    let b1 := (b.setReg .x5 0x47d4).setPC 0x493c
    have jC : Steps im b 1 1 b1 := by
      refine Steps.step fetchC ?_ (Steps.refl _)
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,pb,b1]
      rw [if_pos trivial, show (0x47d0 : Word) + 4 = 0x47d4 from rfl, show (0x47d0 : Word) + signExtend21 0x16c = 0x493c from rfl]
    have hptr : b1.getReg .x10 + (((b1.getReg .x6 + b1.getReg .x7) ^^^ 1#64) <<< 5) =
        addr 3 i (gd.pos.leafAt 3) := by
      have b6 : a.getMem 0x1100 = w (gd.pos.leafAt 3) := (ma 0x1100 (by decide)).trans (dg.leaf 3 (by decide))
      have h10 : b1.getReg .x10 = a.getReg .x10 := rfl
      have h6 : b1.getReg .x6 = a.getMem 0x1100 := rfl
      have h7 : b1.getReg .x7 = (if (a.getMem 0x1100).ult 312#64 then 1#64 else 0#64) * 412#64 + 100#64 := rfl
      rw [h10,h6,h7,ptr,b6]; exact congrArg (w (base 3 i) + ·) addrEq
    obtain ⟨c,sc,pc',_,lo,high,mc⟩ := core_run (l := 3) hcore rfl hi lf hptr
      ((ma _ (by simpa using away 0 (by decide))).trans sib.1)
      ((ma _ (away 8 le_rfl)).trans sib.2.1)
    have pc'' : c.pc = 0x47d4 := by
      rw [pc']; dsimp only [b1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x5 ≠ Reg.x0)]; rfl
    have sConst := symRun_reloc const3B rfl constAt c pc'' trivial
    let d := const3B.res.st.toState c (const3B.res.pc.eval c + (0x47d4#64 - 0x1000#64))
    have pd : d.pc = 0x47e4 := rfl
    have fetchT : fetch im d = some (.base (.JAL .x1 0x3cc)) :=
      (CodeAt.fetch_at callT 0 0x3cc000ef#32 rfl d pd).trans rfl
    let d1 := (d.setReg .x1 0x47e8).setPC 0x4bb0
    have jT : Steps im d 1 1 d1 := by
      refine Steps.step fetchT ?_ (Steps.refl _)
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,pd,d1]
      rw [if_pos trivial, show (0x47e4 : Word) + 4 = 0x47e8 from rfl, show (0x47e4 : Word) + signExtend21 0x3cc = 0x4bb0 from rfl]
    obtain ⟨e,se,pe,ex5,ecarry,me⟩ := tail_finish (l := 3) (s := d1) (retPC := 0x47e8) htail rfl
      (by dsimp only [d1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x1 ≠ Reg.x0)]; rfl) hv
      (by dsimp only [d1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact lo)
      (by dsimp only [d1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact high)
      (by dsimp only [d1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp only [d,SymState.toState_getReg,const3B.res,RegFile.get,E.eval]; decide)
      (by dsimp only [d1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp only [d,SymState.toState_getReg,const3B.res,RegFile.get,E.eval]; decide)
    refine ⟨_,_,_,by decide,by decide,(((((sa.trans sPre).trans jC).trans sc).trans sConst).trans jT).trans se,
      pe,ex5,ecarry,(me _ (by decide)).trans ((mc _).trans spill),fun x hx hy => (me x hx).trans ((mc x).trans (ma x hy))⟩

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Carry

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (skSeedOf)
open Ntt.Pass (w)
open Starts (Parts)
open Fold91 (split_code)
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

def start (l : Fin 3) : Word := ![0x48a8,0x4838,0x47ac] l
def parent (l : Fin 3) : Fin 4 := ⟨l.val+1,by omega⟩
/-- Yukon P5b / S-ROW-STAGE: the pc after row l's carry code (`start l + 4 * Carry.clen (parent l)`). -/
def mid (l : Fin 3) : Word := ![0x48ec,0x4858,0x47e8] l
def entry (l : Fin 3) := mid l + 20
def go (l : Fin 3) : BitVec 32 := ![0xe49fef6f#32,0xee9fef6f#32,0xf65fef6f#32] l
def hit (l : Fin 3) : BitVec 32 := if l.val = 0 then 0x07d0006f else 0x0080006f
def miss (l : Fin 3) : BitVec 32 := ![0xd7dff06f,0xe2dff06f,0xeb5ff06f] l
def next (l : Fin 3) : Word := ![0x51b0,0x48a8,0x4838] l

def sBody : List (BitVec 32) :=
  [0x0462b023,0x00fe01b7,0x5f018193,0x00fa0137,0x00001337,0x0e033903,0x00008067]

theorem sBody_length : sBody.length = 7 := rfl

def setupPre (l : Fin 3) : List (BitVec 32) :=
  [0x00005337,![0x92c30313,0x89830313,0x82830313] l]
def callS (l : Fin 3) : BitVec 32 := ![0x2dc000ef,0x370000ef,0x3e0000ef] l
def sOff (l : Fin 3) : BitVec 21 := ![0x2dc,0x370,0x3e0] l
def setupPost (l : Fin 3) : List (BitVec 32) :=
  [![0x00995913,0x01395913,0x01c95913] l]

def setup (l : Fin 3) : List (BitVec 32) :=
  setupPre l ++ ([callS l] ++ setupPost l)

def code (l : Fin 3) := Carry.code (parent l) ++ (setup l ++ ([go l] ++
    (Store.stage l ++ ([hit l] ++ [miss l]))))

def scanRankCode : List (BitVec 32) :=
  [0x00093503#32,0x00000593#32,0x00066303#32,0x02050063#32,0x00466383#32,0x00460613#32,
   0x00638463#32,0x00158593#32,0x00038313#32,0xfff50513#32,0xfe0514e3#32,0x000f8067#32]

theorem scanRankCode_length : scanRankCode.length = 12 := rfl

/-- Yukon P2b / S4b: the FTS search packet setup (24 words, moved from 0x5e70 to 0x4c58; word 23 re-encoded to j 0x27dc). -/
def ftsArgs : List (BitVec 32) :=
  [0x01000eb7,0xa70e8e93,0x0001a337,0x03833e03,0x00001337,0x0e033603,
   0x00965593,0x0e833503,0x00c51513,0x00450513,0x00114f37,0xd1ff0f13]
def prepSyn0 : List (BitVec 32) :=
  [0x000402b7#32,0xf00f8813#32,0xf60f8e93#32,0x0602b503#32,
   0x08700313#32,0x03900393#32,0xf8000893#32,0xbbcfe0ef#32,0xf89ff06f#32]
def ftsInit : List (BitVec 32) :=
  [0xf58fc0ef#32,0xb51fd06f#32] ++ prepSyn0 ++ [0x00000013#32]
def ftsSetup : List (BitVec 32) := ftsArgs ++ ftsInit
theorem ftsSetup_length : ftsSetup.length = 24 := rfl

def rowHelpers : List (BitVec 32) :=
  Carry.carryCore ++ (Carry.carry02 ++ (Winner.headSub ++
    (Winner.stageFront ++ (FreshRows.stageMiss ++ Store.storeCommon))))
theorem rowHelpers_length : rowHelpers.length = 74 := by
  simp only [rowHelpers,List.length_append,Carry.carryCore_length,Carry.carry02_length,
    Winner.headSub_length,Winner.stageFront_length,FreshRows.stageMiss_length,Store.storeCommon_length]

def sharedRuns : List (BitVec 32) :=
  Carry.tailCode ++ (sBody ++ (FreshRows.dBody ++ Store.aBody))
theorem sharedRuns_length : sharedRuns.length = 42 := rfl

/-- Yukon P5f / S-ROW-STAGE harvest (ours): 108 of 110 banked free words inside `Row.body` hold remaining
`ownerCode` (`ownerMain` 44w @ 0x4a64, `ownerMid2` 5w @ 0x4d54), `ownerHoleB1` (12w @ 0x4b7c),
`prepareCode` tail (`prepBodyD` 14w @ 0x4b14, `prepLCall` 12w @ 0x4b4c, `prepRawLoop` 14w @ 0x5164),
and twins tail (`twinsTest` 2w @ 0x4d68, `twinsBonext` 3w @ 0x519c, `twinsBgindex` 2w @ 0x51a8). -/
def ownerEx : List (BitVec 32) :=
  [0xff813083#32,0xff013403#32,0xfe813483#32,0xfe013903#32,0xfd813983#32,0xfd013a03#32,
   0xfc813a83#32,0xfc013b03#32,0xfb813b83#32,0xfb013c03#32,0xfa813c83#32,0xfa013d03#32,
   0xf9813d83#32,0x00008067#32]
def ownerMain : List (BitVec 32) := [
  0x00001337#32, 0x0e033303#32, 0xfe113c23#32, 0xfe813823#32, 0xfe913423#32, 0xff213023#32, 0xfd313c23#32, 0xfd413823#32,
  0xfd513423#32, 0xfd613023#32, 0xfb713c23#32, 0xfb813823#32, 0xfb913423#32, 0xfba13023#32, 0xf9b13c23#32, 0x000042b7#32,
  0x50a2b023#32, 0x50f2b423#32, 0x50d2b823#32, 0x50e2bc23#32, 0x03059393#32, 0x00730433#32, 0x00e00313#32, 0x6c650e63#32,
  0xb8050a63#32, 0x00100313#32, 0x28651463#32, 0x00300313#32, 0x00459393#32, 0x1ff3f393#32, 0x0085de13#32, 0x009e1e13#32,
  0x01c383b3#32, 0x0055de13#32, 0x007e7e13#32, 0x5262b823#32, 0x5262bc23#32, 0x00839393#32, 0x005e1e13#32, 0x01c383b3#32,
  0x000b04b7#32, 0x007484b3#32, 0x10000a93#32, 0x8fdfe06f#32]
def childPairSub : List (BitVec 32) := [
  0x00741393#32, 0x012383b3#32, 0x01c4ee03#32, 0x000e0863#32, 0x0183ec03#32, 0x00030c93#32, 0x00c0006f#32, 0x00030c13#32,
  0x0583ec83#32, 0x0083ee83#32, 0x0483ef03#32, 0x001c1f93#32, 0x018f8fb3#32, 0x003f9f93#32, 0x01fe86b3#32, 0xfe868693#32,
  0x001c9f93#32, 0x019f8fb3#32, 0x003f9f93#32, 0x01ff0733#32, 0xfe870713#32, 0x00068e93#32, 0x000e0463#32, 0x00070e93#32,
  0x00028067#32]
def prepB2 : List (BitVec 32) := [
  0x0102b803#32, 0x00183413#32, 0x028686b3#32, 0x010686b3#32, 0x00d2b823#32, 0x02f70833#32, 0x010383b3#32, 0x00f60633#32,
  0x04028293#32, 0xfffe0e13#32, 0xf00e1e63#32, 0xfe838813#32, 0x0104b423#32, 0xac1fd06f#32]
def ownerMid2 : List (BitVec 32) := [
  0x00200313#32, 0x00359393#32, 0x1ff3f393#32, 0x0065de13#32, 0xd8dff06f#32]
def twinsTest : List (BitVec 32) := [0x00089463#32, 0xde4ff06f#32, 0xa90fe06f#32]
def prepRawLoop : List (BitVec 32) := [
  0xe69fd0ef#32, 0x08700693#32, 0xfb8fe0ef#32, 0x00afb023#32, 0x00bfb423#32, 0x00cfb823#32, 0x01ee8eb3#32, 0x020f8f93#32,
  0x0ffff293#32, 0xfc029ee3#32, 0x001a0a13#32, 0x343a6063#32, 0x00000a13#32, 0x2dc0006f#32]
def ownerBMID1 : List (BitVec 32) := [0x0027cd03#32, 0x000013b7#32, 0x2503bd83#32, 0xb10fe06f#32]
def hole0 : List (BitVec 32) := ownerMain ++ (childPairSub ++ prepB2)
def hole1 : List (BitVec 32) := ownerEx ++ (ownerMid2 ++ twinsTest)
def hole23 : List (BitVec 32) := prepRawLoop ++ (ownerBMID1 ++ [0x00000013#32])

def body := code 2 ++ (code 1 ++ (code 0 ++ (rowHelpers ++ (hole0 ++ (sharedRuns ++ (ftsSetup ++
    (carryCode ++ (hole1 ++ (Winner.helpers ++ (scanRankCode ++ (DpBoot.embedded ++
    (Store.shared ++ (hole23 ++ Carry.code 0)))))))))))))

def rlen (l : Fin 3) : Nat := ![37,28,35] l

theorem mid_eq (l : Fin 3) : start l + w (4*Carry.clen (parent l)) = mid l := by fin_cases l <;> rfl

theorem length (l : Fin 3) : (code l).length = rlen l := by
  simp only [code,List.length_append,Carry.length,(Store.lengths l).1]
  fin_cases l <;> rfl

theorem body_length : body.length = 649 := by
  simp only [body,List.length_append,length,rowHelpers_length,show hole0.length = 83 from rfl,
    sharedRuns_length,ftsSetup_length,show carryCode.length = 25 from rfl,
    show hole1.length = 22 from rfl,Winner.helpers_length,scanRankCode_length,
    DpBoot.embedded_length,(Store.lengths 0).2,show hole23.length = 19 from rfl,
    Carry.length]
  all_goals decide

shrincs_block setupPre0 := symRun {} (setupPre 0) 0x1000#64 2
shrincs_block setupPre1 := symRun {} (setupPre 1) 0x1000#64 2
shrincs_block setupPre2 := symRun {} (setupPre 2) 0x1000#64 2
shrincs_block sPre1 := symRun {} (sBody.take 1) 0x1000#64 1
shrincs_block sPre2 := symRun {} ((sBody.drop 1).take 5) 0x1000#64 5
shrincs_block setupPost0 := symRun {} (setupPost 0) 0x1000#64 1
shrincs_block setupPost1 := symRun {} (setupPost 1) 0x1000#64 1
shrincs_block setupPost2 := symRun {} (setupPost 2) 0x1000#64 1

variable {l : Fin 3} {p : Parts} {s t : MachineState} {gd : GoodDigest}
    {cache : PrefixCache} {sk : SecretKey} {msg : Message} {top : Scheme.Top}
    {x : BitVec 256} {fuel i j n : Nat} {q : VT × VT}

structure Layout (p : Parts) : Prop where
  extra : p.extra = []
  yes : p.win = 0x2410206f
  no : p.fail = 0x6210206f

theorem data_addr (fit : p.Fits) (layout : Layout p) : dataBase p.runtime = 0xfe05f0 := by
  have eq := (Link.linked (Link.conversions p.body) _ (p.data_fit fit).1 (p.data_fit fit).2).2.2.2.1
  change dataBase p.runtime + 74624 + (p.extra ++ Sr.UO.Retry.Lower.books).length = 0xff35b0 at eq
  rw [List.length_append,layout.extra,List.length_nil,Sr.UO.Retry.Lower.books_length] at eq
  omega

structure At (p : Parts) (l : Fin 3) : Prop where
  carry : CodeAt p.image (start l) (Carry.code (parent l))
  carryCoreAt : CodeAt p.image 0x493c Carry.carryCore
  carry02At : CodeAt p.image 0x4958 Carry.carry02
  tailR : CodeAt p.image 0x4bb0 Carry.tailCode
  sShared : CodeAt p.image 0x4bd0 sBody
  args : CodeAt p.image (mid l) (setup l)
  launch : CodeAt p.image (mid l+16) [go l]
  linked : Store.Linked p (entry l) 0x5110 l
  yes : CodeAt p.image (entry l+52) [hit l]
  no : CodeAt p.image (entry l+56) [miss l]

theorem placed (h : Layout p) (hc : CodeAt p.image (start l) (code l))
    (carryCoreAt : CodeAt p.image 0x493c Carry.carryCore)
    (carry02At : CodeAt p.image 0x4958 Carry.carry02)
    (headAt : CodeAt p.image 0x4978 Winner.headSub)
    (frontAt : CodeAt p.image 0x49c8 Winner.stageFront)
    (missAt : CodeAt p.image 0x49f0 FreshRows.stageMiss)
    (storeCommonAt : CodeAt p.image 0x4a24 Store.storeCommon)
    (tailR : CodeAt p.image 0x4bb0 Carry.tailCode)
    (sShared : CodeAt p.image 0x4bd0 sBody)
    (dShared : CodeAt p.image 0x4bec FreshRows.dBody)
    (aShared : CodeAt p.image 0x4c10 Store.aBody)
    (helpers : CodeAt p.image 0x4d74 Winner.helpers)
    (sh : CodeAt p.image 0x5110 Store.shared) : At p l := by
  obtain ⟨c,r⟩ := split_code hc
  rw [Fold91.next,Carry.length] at r
  change CodeAt p.image (start l+w (4*Carry.clen (parent l))) _ at r
  rw [mid_eq] at r
  obtain ⟨a,r⟩ := split_code r
  change CodeAt p.image (mid l+16) _ at r
  obtain ⟨g,r⟩ := split_code r
  change CodeAt p.image (mid l+16+4) _ at r
  rw [BitVec.add_assoc] at r
  obtain ⟨stage,r⟩ := split_code r
  rw [Fold91.next,(Store.lengths l).1] at r
  change CodeAt p.image (entry l+52) _ at r
  obtain ⟨yes,no⟩ := split_code r
  change CodeAt p.image (entry l+52+4) _ at no
  rw [BitVec.add_assoc] at no
  have entryPlace : entry l = Winner.entryPC l := by fin_cases l <;> rfl
  have searchPlace : entry l + 8 = FreshRows.searchPC l := by fin_cases l <;> rfl
  have storePlace : entry l + 44 = Store.storePC l := by fin_cases l <;> rfl
  refine ⟨c,carryCoreAt,carry02At,tailR,sShared,a,g,
    Store.linked headAt frontAt missAt storeCommonAt helpers dShared aShared
      entryPlace searchPlace storePlace stage sh ?_ ?_,yes,no⟩
  · rw [h.yes]; exact ⟨0x2a40,rfl,rfl⟩
  · rw [h.no]; exact ⟨0x2e20,rfl,rfl⟩

theorem scan_and_embedded_at {im : Image} (hc : CodeAt im 0x47ac body) :
    CodeAt im 0x4e38 scanRankCode ∧ CodeAt im 0x4e68 DpBoot.embedded := by
  obtain ⟨_,r⟩ := split_code hc
  rw [Fold91.next,length] at r
  change CodeAt im 0x4838 _ at r
  obtain ⟨_,r⟩ := split_code r
  rw [Fold91.next,length] at r
  change CodeAt im 0x48a8 _ at r
  obtain ⟨_,r⟩ := split_code r
  rw [Fold91.next,length] at r
  change CodeAt im 0x493c _ at r
  obtain ⟨_,r⟩ := split_code r
  rw [Fold91.next,rowHelpers_length] at r
  change CodeAt im 0x4a64 _ at r
  obtain ⟨_,r⟩ := split_code r
  rw [Fold91.next,show hole0.length = 83 from rfl] at r
  change CodeAt im 0x4bb0 _ at r
  obtain ⟨_,r⟩ := split_code r
  rw [Fold91.next,sharedRuns_length] at r
  change CodeAt im 0x4c58 _ at r
  obtain ⟨_,r⟩ := split_code r
  rw [Fold91.next,ftsSetup_length] at r
  change CodeAt im 0x4cb8 _ at r
  obtain ⟨_,r⟩ := split_code r
  rw [Fold91.next,show carryCode.length = 25 from rfl] at r
  change CodeAt im 0x4d1c _ at r
  obtain ⟨_,r⟩ := split_code r
  rw [Fold91.next,show hole1.length = 22 from rfl] at r
  change CodeAt im 0x4d74 _ at r
  obtain ⟨_,r⟩ := split_code r
  rw [Fold91.next,Winner.helpers_length] at r
  change CodeAt im 0x4e38 _ at r
  obtain ⟨scan,r⟩ := split_code r
  rw [Fold91.next,scanRankCode_length] at r
  change CodeAt im 0x4e68 _ at r
  exact ⟨scan,(split_code r).1⟩

structure HolesAt (im : Image) : Prop where
  ownMain : CodeAt im 0x4a64 ownerMain
  childSub : CodeAt im 0x4b14 childPairSub
  bR2 : CodeAt im 0x4b78 prepB2
  ownMid2 : CodeAt im 0x4d54 ownerMid2
  twTest : CodeAt im 0x4d68 twinsTest
  rawLoop : CodeAt im 0x5164 prepRawLoop
  ownBMID1 : CodeAt im 0x519c ownerBMID1
  pSyn0 : CodeAt im 0x4c90 prepSyn0
  pSyn1 : CodeAt im 0x4c38 Store.prepSyn1

theorem linked (h : Layout p) (hc : CodeAt p.image 0x47ac body) :
    (∀ k, At p k) ∧ CodeAt p.image 0x4bb0 Carry.tailCode ∧
    CodeAt p.image 0x4c58 ftsSetup ∧ CodeAt p.image 0x4cb8 carryCode ∧
    CodeAt p.image 0x4d1c ownerEx ∧ CodeAt p.image 0x51b0 (Carry.code 0) ∧
    HolesAt p.image := by
  obtain ⟨a,r⟩ := split_code hc
  rw [Fold91.next,length] at r
  change CodeAt p.image 0x4838 _ at r
  obtain ⟨b,r⟩ := split_code r
  rw [Fold91.next,length] at r
  change CodeAt p.image 0x48a8 _ at r
  obtain ⟨c,r⟩ := split_code r
  rw [Fold91.next,length] at r
  change CodeAt p.image 0x493c _ at r
  obtain ⟨rHlp,r⟩ := split_code r
  rw [Fold91.next,rowHelpers_length] at r
  change CodeAt p.image 0x4a64 _ at r
  obtain ⟨cCore,rh1⟩ := split_code rHlp
  rw [Fold91.next,Carry.carryCore_length] at rh1
  change CodeAt p.image 0x4958 _ at rh1
  obtain ⟨c02,rh1⟩ := split_code rh1
  rw [Fold91.next,Carry.carry02_length] at rh1
  change CodeAt p.image 0x4978 _ at rh1
  obtain ⟨hSub,rh1⟩ := split_code rh1
  rw [Fold91.next,Winner.headSub_length] at rh1
  change CodeAt p.image 0x49c8 _ at rh1
  obtain ⟨sFront,rh1⟩ := split_code rh1
  rw [Fold91.next,Winner.stageFront_length] at rh1
  change CodeAt p.image 0x49f0 _ at rh1
  obtain ⟨sMiss,sCom⟩ := split_code rh1
  rw [Fold91.next,FreshRows.stageMiss_length] at sCom
  change CodeAt p.image 0x4a24 _ at sCom
  obtain ⟨h0,r⟩ := split_code r
  obtain ⟨ownM,h0r⟩ := split_code h0
  rw [Fold91.next,show ownerMain.length = 44 from rfl] at h0r
  change CodeAt p.image 0x4b14 _ at h0r
  obtain ⟨cpS,b2S⟩ := split_code h0r
  rw [Fold91.next,show childPairSub.length = 25 from rfl] at b2S
  change CodeAt p.image 0x4b78 _ at b2S
  rw [Fold91.next,show hole0.length = 83 from rfl] at r
  change CodeAt p.image 0x4bb0 _ at r
  obtain ⟨shRuns,r⟩ := split_code r
  rw [Fold91.next,sharedRuns_length] at r
  change CodeAt p.image 0x4c58 _ at r
  obtain ⟨tailR,r1⟩ := split_code shRuns
  rw [Fold91.next,Carry.tailCode_length] at r1
  change CodeAt p.image 0x4bd0 _ at r1
  obtain ⟨sSh,r1⟩ := split_code r1
  rw [Fold91.next,sBody_length] at r1
  change CodeAt p.image 0x4bec _ at r1
  obtain ⟨dSh,aSh⟩ := split_code r1
  rw [Fold91.next,FreshRows.dBody_length] at aSh
  change CodeAt p.image 0x4c10 _ at aSh
  obtain ⟨fSet,r⟩ := split_code r
  rw [Fold91.next,ftsSetup_length] at r
  change CodeAt p.image 0x4cb8 _ at r
  obtain ⟨cCode,r⟩ := split_code r
  rw [Fold91.next,show carryCode.length = 25 from rfl] at r
  change CodeAt p.image 0x4d1c _ at r
  obtain ⟨h1,r⟩ := split_code r
  obtain ⟨exCode,h1r⟩ := split_code h1
  rw [Fold91.next,show ownerEx.length = 14 from rfl] at h1r
  change CodeAt p.image 0x4d54 _ at h1r
  obtain ⟨oM2,twT⟩ := split_code h1r
  rw [Fold91.next,show ownerMid2.length = 5 from rfl] at twT
  change CodeAt p.image 0x4d68 _ at twT
  rw [Fold91.next,show hole1.length = 22 from rfl] at r
  change CodeAt p.image 0x4d74 _ at r
  obtain ⟨helpers,r⟩ := split_code r
  rw [Fold91.next,Winner.helpers_length] at r
  change CodeAt p.image 0x4e38 _ at r
  obtain ⟨_,r⟩ := split_code r
  rw [Fold91.next,scanRankCode_length] at r
  change CodeAt p.image 0x4e68 _ at r
  obtain ⟨_,r⟩ := split_code r
  rw [Fold91.next,DpBoot.embedded_length] at r
  change CodeAt p.image 0x5110 _ at r
  obtain ⟨sh,r⟩ := split_code r
  rw [Fold91.next,(Store.lengths 0).2] at r
  change CodeAt p.image 0x5164 _ at r
  obtain ⟨h23,f⟩ := split_code r
  obtain ⟨rLp,h23r⟩ := split_code h23
  rw [Fold91.next,show prepRawLoop.length = 14 from rfl] at h23r
  change CodeAt p.image 0x519c _ at h23r
  obtain ⟨oBM1,_⟩ := split_code h23r
  rw [Fold91.next,show hole23.length = 19 from rfl] at f
  change CodeAt p.image 0x51b0 _ at f
  have pSyn0At : CodeAt p.image 0x4c90 prepSyn0 := by
    have h := CodeAt.sub fSet 14 9 (by decide)
    rwa [show (ftsSetup.drop 14).take 9 = prepSyn0 by decide] at h
  have pSyn1At : CodeAt p.image 0x4c38 Store.prepSyn1 := by
    have h := CodeAt.sub aSh 10 8 (by decide)
    rwa [show (Store.aBody.drop 10).take 8 = Store.prepSyn1 by decide] at h
  refine ⟨fun k => placed h ?_ cCore c02 hSub sFront sMiss sCom tailR sSh dSh aSh helpers sh,
    tailR,fSet,cCode,exCode,f,⟨ownM,cpS,b2S,oM2,twT,rLp,oBM1,pSyn0At,pSyn1At⟩⟩
  fin_cases k
  · exact c
  · exact b
  · exact a

theorem launch_run (fit : p.Fits) (layout : Layout p) (hc : At p l)
    (hp : s.pc = mid l) (hx5 : s.getReg .x5 = 0x1a000) (pos : s.getMem 0x10e0 = w gd.pos.nat) :
    ∃ t, Steps p.image s 12 12 t ∧ t.pc = Starts.pc (Winner.layer l) ∧
      t.getReg .x30 = entry l ∧
      t.getReg .x3 = w (dataBase p.runtime) ∧ t.getReg .x18 = w (htTree l gd.pos.nat) ∧
      t.getMem 0x1a040 = entry l+44 ∧ ∀ a, a ≠ 0x1a040 → t.getMem a = s.getMem a := by
  have tr : w gd.pos.nat >>> (htBitOffset l + htHeight l) = w (htTree l gd.pos.nat) := by
    rw [w,bv_shr_ofNat_eq _ _ (Short.pos_lt gd.pos)]; rfl
  obtain ⟨preAt,r⟩ := split_code hc.args
  change CodeAt p.image (mid l+8) _ at r
  obtain ⟨callAt,postAt⟩ := split_code r
  change CodeAt p.image (mid l+8+4) _ at postAt
  rw [BitVec.add_assoc] at postAt
  have step1 : ∃ u, Steps p.image s 2 2 u ∧ u.pc = mid l+8 ∧
      u.getReg .x5 = 0x1a000 ∧ u.getReg .x6 = entry l+44 ∧ ∀ a, u.getMem a = s.getMem a := by
    fin_cases l
    · exact ⟨_,symRun_reloc setupPre0 rfl preAt s hp trivial,rfl,hx5,rfl,fun _ => rfl⟩
    · exact ⟨_,symRun_reloc setupPre1 rfl preAt s hp trivial,rfl,hx5,rfl,fun _ => rfl⟩
    · exact ⟨_,symRun_reloc setupPre2 rfl preAt s hp trivial,rfl,hx5,rfl,fun _ => rfl⟩
  obtain ⟨u,s1,pu,u5,u6,mu⟩ := step1
  have decS : decodeInstruction (callS l) = some (.base (.JAL .x1 (sOff l))) := by fin_cases l <;> rfl
  have tgtS : mid l+8 + signExtend21 (sOff l) = 0x4bd0 := by fin_cases l <;> rfl
  have jS := Steps.of_jal_ra ((CodeAt.fetch_at callAt 0 (callS l) rfl u
    (pu.trans (BitVec.add_zero _).symm)).trans decS)
  rw [pu,tgtS] at jS
  let u1 := (u.setReg .x1 (mid l+8+4)).setPC 0x4bd0
  change Steps p.image u 1 1 u1 at jS
  have u1_x5 : u1.getReg .x5 = 0x1a000 := u5
  have u1_x6 : u1.getReg .x6 = entry l+44 := u6
  have u1_mem : ∀ a, u1.getMem a = s.getMem a := mu
  have hsPre1 : CodeAt p.image 0x4bd0 (sBody.take 1) := by
    simpa using CodeAt.sub hc.sShared 0 1 (by decide)
  have hsPre2 : CodeAt p.image 0x4bd4 ((sBody.drop 1).take 5) := by
    simpa using CodeAt.sub hc.sShared 1 5 (by decide)
  have s2a := symRun_reloc sPre1 rfl hsPre1 u1 rfl (by
    simp only [Result.obligs,sPre1.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,u1_x5]; decide)
  let v0 := sPre1.res.st.toState u1 (sPre1.res.pc.eval u1 + (0x4bd0#64 - 0x1000#64))
  have s2b := symRun_reloc sPre2 rfl hsPre2 v0 (bv_reloc_pc0 0x4bd0#64 4) (by
    simp only [Result.obligs,sPre2.res,Oblig.all])
  let v := sPre2.res.st.toState v0 (sPre2.res.pc.eval v0 + (0x4bd4#64 - 0x1000#64))
  have retS := Steps.of_ret hc.sShared 6 rfl v (by
    have h := bv_reloc_pc0 0x4bd4#64 20; exact h)
  have raS : v.getReg .x1 &&& ~~~1#64 = mid l+12 := by
    change (mid l+8+4) &&& ~~~1#64 = mid l+12
    fin_cases l <;> rfl
  rw [raS] at retS
  let v1 := v.setPC (mid l+12)
  change Steps p.image v 1 1 v1 at retS
  have v0_mem : v0.getMem 0x1a040 = entry l+44 ∧ ∀ a, a ≠ 0x1a040 → v0.getMem a = s.getMem a := by
    constructor
    · simp [v0,SymState.toState_getMem,sPre1.res,memEval,Addr.eval,E.eval,u1_x5,u1_x6]
    · intro a ha
      simp [v0,SymState.toState_getMem,sPre1.res,memEval,Addr.eval,E.eval,u1_x5,show a ≠ 0x1a040#64 from ha,u1_mem]
  have v1_mem : v1.getMem 0x1a040 = entry l+44 ∧ ∀ a, a ≠ 0x1a040 → v1.getMem a = s.getMem a := v0_mem
  have v1_x3 : v1.getReg .x3 = w 0xfe05f0 := rfl
  have v1_x18 : v1.getReg .x18 = w gd.pos.nat := by
    change v0.getMem 0x10e0 = w gd.pos.nat
    exact (v0_mem.2 0x10e0 (by decide)).trans pos
  have step3 : ∃ t, Steps p.image v1 1 1 t ∧ t.pc = mid l+16 ∧
      t.getReg .x3 = w 0xfe05f0 ∧ t.getReg .x18 = w (htTree l gd.pos.nat) ∧
      ∀ a, t.getMem a = v1.getMem a := by
    fin_cases l
    · exact ⟨_,symRun_reloc setupPost0 rfl postAt v1 rfl trivial,rfl,v1_x3,
        by simp [SymState.toState_getReg,setupPost0.res,RegFile.get,E.eval,BinOp.eval,v1_x18]; exact tr,fun _ => rfl⟩
    · exact ⟨_,symRun_reloc setupPost1 rfl postAt v1 rfl trivial,rfl,v1_x3,
        by simp [SymState.toState_getReg,setupPost1.res,RegFile.get,E.eval,BinOp.eval,v1_x18]; exact tr,fun _ => rfl⟩
    · exact ⟨_,symRun_reloc setupPost2 rfl postAt v1 rfl trivial,rfl,v1_x3,
        by simp [SymState.toState_getReg,setupPost2.res,RegFile.get,E.eval,BinOp.eval,v1_x18]; exact tr,fun _ => rfl⟩
  obtain ⟨t,s3,pt,gp,tree,mt⟩ := step3
  rw [data_addr fit layout]
  let off : BitVec 21 := ![0x1fee48,0x1feee8,0x1fef64] l
  have fetchGo : fetch p.image t = some (.base (.JAL .x30 off)) :=
    (CodeAt.fetch_at hc.launch 0 (go l) rfl t (pt.trans (BitVec.add_zero _).symm)).trans
      (by fin_cases l <;> rfl)
  let t1 := (t.setReg .x30 (entry l)).setPC (Starts.pc (Winner.layer l))
  have stepGo : Steps p.image t 1 1 t1 := by
    refine Steps.step fetchGo ?_ (Steps.refl _)
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,pt,t1]
    rw [if_pos trivial, show mid l + 16 + 4 = entry l by fin_cases l <;> rfl,
      show mid l + 16 + signExtend21 off = Starts.pc (Winner.layer l) by dsimp only [off]; fin_cases l <;> rfl]
  exact ⟨t1,(((((s1.trans jS).trans s2a).trans s2b).trans retS).trans s3).trans stepGo,rfl,
    by dsimp only [t1]; rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide)],
    gp,tree,(mt _).trans v1_mem.1,fun a ha => (mt a).trans (v1_mem.2 a ha)⟩

def frame (l : Fin 3) : List (Nat × Nat) :=
  [(0x1a038,0x1a048),(0x1a048+8*(l.val+1),0x1a050+8*(l.val+1))]

theorem prepare (fit : p.Fits) (layout : Layout p) (hc : At p l)
    (hp : s.pc = start l) (hn : n < 26)
    (key : (parent l).val ≠ 3 → s.getReg .x20 = w (Retry.recordAt (l.val+1) n))
    (pair : PairAt s (w (Carry.base (parent l) n)) (htShape (l.val+1)) q) (dg : DigMem s gd) :
    ∃ t k c, k ≤ Carry.kbound (parent l) + 12 ∧ c ≤ Carry.cbound (parent l) + 12 ∧
      Steps p.image s k c t ∧ t.pc = Starts.pc (Winner.layer l) ∧ t.getReg .x30 = entry l ∧
      t.getReg .x3 = w (dataBase p.runtime) ∧ t.getReg .x18 = w (htTree l gd.pos.nat) ∧
      t.getMem 0x1a040 = entry l+44 ∧
      t.getMem 0x1a038 = w (auth0Strip (l.val+1) (sibling gd.pos (l.val+1) q)).2 ∧
      t.getMem (Carry.slot (parent l)) = s.getReg .x20 ∧ MemEqOutside (frame l) s t := by
  have place : start l = Carry.codeStart (parent l) := by fin_cases l <;> rfl
  obtain ⟨b,kb,cb,hkb,hcb,sb,pb,bx5,carry,slot,mb⟩ :=
    Carry.run hc.carryCoreAt hc.carry02At hc.tailR place hc.carry hp hn key pair dg
  have pb' : b.pc = mid l := pb.trans (by fin_cases l <;> rfl)
  obtain ⟨t,bt,pt,x30,base,tr,tag,mt⟩ := launch_run (gd := gd) fit layout hc pb' bx5
    ((mb _ (by decide) (by fin_cases l <;> decide)).trans dg.pos)
  refine ⟨_,_,_,by omega,by omega,sb.trans bt,pt,x30,base,tr,tag,(mt _ (by decide)).trans carry,
    (mt _ (by fin_cases l <;> decide)).trans slot,?_⟩
  intro a ha
  simp [frame] at ha
  refine (mt a ?_).trans (mb a ?_ ?_)
  all_goals rintro rfl
  · change (106560 < _ ∨ _ ≤ 106560) ∧ _ at ha; omega
  · change (106552 < _ ∨ _ ≤ 106552) ∧ _ at ha; omega
  · have eq : (Carry.slot (parent l)).toNat = 0x1a048+8*(l.val+1) := by fin_cases l <;> rfl
    rw [eq] at ha
    omega

def endPC (l : Fin 3) (y : Store.Answer) : Word :=
  if y.isSome then next l else Resume.exitPC 0x4334 (l.val+1)

theorem dispatch (hc : At p l) {y : Store.Answer} (out : Store.result (entry l) l gd j cache s y) :
    Steps p.image s 1 1 (s.setPC (endPC l y)) := by
  cases y with
  | none =>
    have step := Sr.UO.Retry.jump hc.no (![0x1ffd7c,0x1ffe2c,0x1ffeb4] l)
      (by fin_cases l <;> rfl) out.1
    have eq : entry l+56 + signExtend21 (![0x1ffd7c,0x1ffe2c,0x1ffeb4] l) = endPC l none :=
      by fin_cases l <;> rfl
    rwa [eq] at step
  | some z =>
    obtain ⟨win,a,c⟩ := z
    have step := Sr.UO.Retry.jump hc.yes (![0x87c,8,8] l) (by fin_cases l <;> rfl) out.1
    have eq : entry l+52 + signExtend21 (![0x87c,8,8] l) = endPC l (some (win,a,c)) :=
      by fin_cases l <;> rfl
    rwa [eq] at step

def budget (l : Fin 3) := (Carry.kbound (parent l) + 12) + Store.budget l + 1
def charge (l : Fin 3) := (SFit.fresh l + Sr.UO.Retry.Lower.price (Winner.layer l) - 100) + (Carry.cbound (parent l) + 13)

def result (l : Fin 3) (gd : GoodDigest) (j : Nat) (cache : PrefixCache)
    (t : MachineState) : Store.Answer → Prop
  | none => t.pc = Resume.exitPC 0x4334 (l.val+1) ∧ Resume.Pending t j cache
  | some (win,active,c) =>
    t.pc = next l ∧ Resume.Pending t j c ∧ (∀ k < l.val, (Retry.wins k c.wins).length ≤ j) ∧
    (∃ i < 26, t.getReg .x20 = w (Retry.recordAt l i) ∧ Retry.WinAt t l i (htTree l gd.pos.nat) win) ∧
    Fold91.Trace.Recorded (Winner.layer l) (gd.pos.leafAt l) active t

structure Done (p : Parts) (l : Fin 3) (gd : GoodDigest) (sk : SecretKey) (msg : Message)
    (top : Scheme.Top) (x : BitVec 256) (fuel i j : Nat) (cache : PrefixCache)
    (s t : MachineState) (y : Store.Answer) (c : ExecCost) : Prop where
  cycles : c.cycles ≤ charge l
  mem : MemEqOutside (frame l ++ Store.effects l cache) s t
  checkpoint : Resume.Saved p t sk msg top x fuel i j gd.pos
  digest : DigMem t gd
  slot : t.getMem (Carry.slot (parent l)) = s.getReg .x20
  out : result l gd j cache t y
  valid : ∀ win active c, y = some (win,active,c) → Range.Valid active

theorem finish {y : Store.Answer} (h : Store.result (entry l) l gd j cache s y) :
    result l gd j cache (s.setPC (endPC l y)) y := by
  match y with
  | none => exact ⟨rfl,h.2.prefixAt.keep (s := s) (fun _ _ => rfl),h.2.one,h.2.zero⟩
  | some (win,a,c) =>
    obtain ⟨_,ready,lower,⟨k,hk,ptr,winAt⟩,trace⟩ := h
    refine ⟨rfl,⟨ready.prefixAt.keep (s := s) (fun _ _ => rfl),ready.one,ready.zero⟩,lower,
      ⟨k,hk,ptr,winAt.bound,winAt.key,?_,winAt.size,winAt.digit⟩,?_⟩
    · exact Release.pair (a := Retry.heap l k) (b := Retry.heap l k) (s := s)
        (by omega) (fun _ _ => rfl) winAt.pair
    · exact FreshRows.recorded_keep (s := s) (fun _ _ _ => rfl) trace

theorem slot_keep (a : Store.Ready s j l cache) (cap : j ≤ REJ_CAP)
    (mem : MemEqOutside (Store.effects l cache) s t) :
    t.getMem (Carry.slot (parent l)) = s.getMem (Carry.slot (parent l)) := by
  have n := a.2 l le_rfl
  change j ≤ 25 at cap
  obtain ⟨lo,sep,_,_⟩ := Store.bounds l (show (Retry.wins l cache.wins).length < 26 by omega)
  have := FreshRows.slab_room l
  have ne : l.val ≠ 3 := by omega
  apply mem
  rw [show (Carry.slot (parent l)).toNat = 0x1a048+8*(l.val+1) by fin_cases l <;> rfl]
  simp [Store.effects,FreshRows.workFrame,SFit.treeFrame,ne,FreshRows.searchFrame,Store.frame,Store.count]
  omega

theorem run (fit : p.Fits) (layout : Layout p) (hc : At p l) (cap : j ≤ REJ_CAP)
    (hp : s.pc = start l) (hn : n < 26)
    (key : (parent l).val ≠ 3 → s.getReg .x20 = w (Retry.recordAt (l.val+1) n))
    (pair : PairAt s (w (Carry.base (parent l) n)) (htShape (l.val+1)) q)
    (sv : Resume.Saved p s sk msg top x fuel i j gd.pos) (dg : DigMem s gd)
    (a : Store.Ready s j l cache) :
    SimRun p.image s (signTreeS (againU fullUP) (skSeedOf sk) gd.pos l
      (sibling gd.pos (l.val+1) q) cache) (budget l) (Done p l gd sk msg top x fuel i j cache s) := by
  obtain ⟨b,kb,cb,hkb,hcb,sb,pb,x30,gp,tr,tag,carry,slot,mem⟩ := prepare fit layout hc hp hn key pair dg
  have checkpoint := sv.keep (t := b) fit (by
    intro z hz
    apply mem
    simp [frame]; omega)
  have dg' := Winner.digest_keep (t := b) dg (by
    intro z lo hi
    apply mem
    simp [frame]; omega)
  have live : Store.Ready b j l cache :=
    ⟨⟨a.1.prefixAt.keep (by
      intro z hz
      apply mem
      rw [bv_ofNat_toNat_of_lt (by omega)]
      simp [frame]; omega),a.1.one,a.1.zero⟩,a.2⟩
  have call := Store.signTree_run fit hc.linked cap pb x30 gp tr tag checkpoint dg' live _ carry
  have checked := call.inv (Range.selected _ _ _ _ _ _)
  refine SimRun.conseq (P₁ := Done p l gd sk msg top x fuel i j cache s)
    (SimRun.then_steps_var (M := 1) (SimRun.steps_then sb checked) ?_) (by unfold budget; omega)
    (fun _ _ _ h _ => h)
  rintro t y _ ⟨c,⟨h,valid⟩,_,rfl⟩ _
  refine ⟨1,1,_,le_rfl,dispatch hc h.out,?_,?_,h.checkpoint.keep fit (fun _ _ => rfl),
    Winner.digest_keep h.digest (fun _ _ _ => rfl),(slot_keep live cap h.frame).trans slot,finish h.out,valid⟩
  · have := h.cycles
    simp only [charge,ExecCost.add]; omega
  · intro z hz
    rw [List.forall_mem_append] at hz
    exact (h.frame z hz.2).trans (mem z hz.1)

open OracleComp OracleSpec StrideRun
abbrev Outcome := PrefixCache ⊕ Sig

def post (p : Parts) (gd : GoodDigest) (sk : SecretKey) (msg : Message)
    (top : Scheme.Top) (x : BitVec 256) (fuel i j bill : Nat)
    (t : MachineState) (y : Outcome) (c : ExecCost) :=
  c.cycles ≤ bill ∧ match y with
    | .inr sig => Loop.Done p.image t (some sig)
    | .inl cache' =>
      ∃ l < 4, ∃ prev, cache' = prev.mark gd.pos l ∧ t.pc = Resume.exitPC 0x4334 l ∧
        Resume.Saved p t sk msg top x fuel i j gd.pos ∧ Resume.Pending t j prev

theorem row_then {steps bill : Nat} {f : Store.Answer → OracleComp HashSpec Outcome}
    (call : SimRun p.image s (signTreeS (againU fullUP) (skSeedOf sk) gd.pos l
      (sibling gd.pos (l.val+1) q) cache) (budget l) (Done p l gd sk msg top x fuel i j cache s))
    (fail : f none = pure (.inl (cache.mark gd.pos (l.val+1))))
    (work : ∀ t win active c k, Done p l gd sk msg top x fuel i j cache s t
      (some (win,active,c)) k →
      SimRun p.image t (f (some (win,active,c))) steps (post p gd sk msg top x fuel i j bill)) :
    SimRun p.image s (signTreeS (againU fullUP) (skSeedOf sk) gd.pos l
      (sibling gd.pos (l.val+1) q) cache >>= f) (budget l+steps)
      (post p gd sk msg top x fuel i j (charge l+bill)) := by
  refine SimRun.bind_flat call ?_
  intro t y k h _
  have bound := h.cycles
  match y with
  | none =>
    rw [fail]
    refine (SimRun.of_steps_val _ (Steps.refl _)).conseq (Nat.zero_le _) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨by simp only [ExecCost.add]; omega,l.val+1,by omega,cache,rfl,
      h.out.1,h.checkpoint,h.out.2⟩
  | some (win,active,c) =>
    refine (work t win active c k h).conseq le_rfl ?_
    rintro u z a ⟨bound',out⟩ _
    exact ⟨Nat.add_le_add bound bound',out⟩

theorem descend {r : Fin 3} (hr : l.val = r.val+1)
    {w' : Selected} {act : Active} {nextCache : PrefixCache} {cost : ExecCost}
    (fit : p.Fits) (layout : Layout p) (hc : At p r) (cap : j ≤ REJ_CAP)
    (h : Done p l gd sk msg top x fuel i j cache s t (some (w',act,nextCache)) cost) :
    SimRun p.image t (signTreeS (againU fullUP) (skSeedOf sk) gd.pos r
      (sibling gd.pos (r.val+1) w'.pair) nextCache) (budget r)
      (Done p r gd sk msg top x fuel i j nextCache t) := by
  obtain ⟨pos,ready,bounds,⟨idx,hi,ptr,win⟩,_⟩ := h.out
  have dst : next l = start r := by fin_cases l <;> fin_cases r <;> first | rfl | contradiction
  refine run fit layout hc cap (pos.trans dst) hi (fun _ => ?_) ?_ h.checkpoint h.digest
    ⟨ready,fun k hk => bounds k (by omega)⟩
  · rw [← hr]; exact ptr
  · have ne : (parent r).val ≠ 3 := by change r.val+1 ≠ 3; omega
    rw [Carry.base,if_neg ne,show (parent r).val = r.val+1 from rfl,← hr]
    exact win.pair

def last (sk : SecretKey) (top : Scheme.Top) (x : BitVec 256) (i : Nat)
    (gd : GoodDigest) (c : PrefixCache) (w2 w1 w0 : Selected) (a2 a1 a0 : Active) :
    OracleComp HashSpec Outcome := do
  let some (f,d0) ← ftsOfferU (againU fullUP) (skSeedOf sk) gd (sibling gd.pos 0 w0.pair)
    | return .inl (c.mark gd.pos 0)
  let o3 ← signTopM (skSeedOf sk) top gd.pos w2.word
  let os := [openLayer gd.pos 0 w0 a0 d0,openLayer gd.pos 1 w1 a1 w0.word,
    openLayer gd.pos 2 w2 a2 w1.word,o3]
  return .inr (encodeSig (mkSig (saltAt (saltSeed x) i) gd.pos f fun k => os.getD k o3))

def left := SG_TRY - 850 - budget 2 - budget 1 - budget 0 - Carry.kbound 0
def remaining := SG_TRY - 850 - charge 2 - charge 1 - charge 0 - Carry.cbound 0

theorem prices : budget 2+(budget 1+(budget 0+(Carry.kbound 0+left))) ≤ SG_TRY-850 ∧
    charge 2+(charge 1+(charge 0+(Carry.cbound 0+remaining))) ≤ SG_TRY-850 := by
  constructor <;> decide

def Finish (p : Parts) : Prop :=
  ∀ {sk msg top x fuel i j gd} {w2 w1 w0 : Selected} {a2 a1 a0 : Active}
    {s u v b t : MachineState} {cache c2 c1 c0 : PrefixCache} {k2 k1 k0},
    CacheRange top.cache → i+fuel = M_FTS → j ≤ REJ_CAP →
    Done p 2 gd sk msg top x fuel i j cache s u (some (w2,a2,c2)) k2 →
    Done p 1 gd sk msg top x fuel i j c2 u v (some (w1,a1,c1)) k1 →
    Done p 0 gd sk msg top x fuel i j c1 v b (some (w0,a0,c0)) k0 →
    t.pc = 0x51d0 → t.getMem 0x1a038 = w (auth0Strip 0 (sibling gd.pos 0 w0.pair)).2 →
    t.getMem (Carry.slot 0) = b.getReg .x20 →
    (∀ a, a ≠ 0x1a038 → a ≠ Carry.slot 0 → t.getMem a = b.getMem a) →
    SimRun p.image t (last sk top x i gd c0 w2 w1 w0 a2 a1 a0) left
      (post p gd sk msg top x fuel i j remaining)

theorem trees (fit : p.Fits) (layout : Layout p) (hc : ∀ k, At p k)
    (tailR : CodeAt p.image 0x4bb0 Carry.tailCode)
    (carry : CodeAt p.image 0x51b0 (Carry.code 0)) (work : Finish p) :
    Resume.Trees p 0x4334 := by
  intro sk msg top x fuel i j cache s gd range total cap hp sv pref dig _ _ fail
  have ready : Store.Ready s j 2 cache :=
    ⟨Resume.Pending.start pref cap,fun k hk => (pref.win k (by omega)).1⟩
  have first := run (gd := gd) (q := top.pair) fit layout (hc 2) cap hp (by decide : 0 < 26)
    (fun h => False.elim (h rfl)) sv.heap sv dig ready
  unfold signAttemptS
  rw [if_neg (by simp [fail])]
  refine SimRun.conseq (P₁ := post p gd sk msg top x (fuel+1) i j
    (charge 2+(charge 1+(charge 0+(Carry.cbound 0+remaining))))) ?_ prices.1
    (fun _ _ _ h _ => ⟨h.1.trans prices.2,h.2⟩)
  refine row_then first rfl ?_
  intro u w2 a2 c2 k2 d2
  refine row_then (descend rfl fit layout (hc 1) cap d2) rfl ?_
  intro v w1 a1 c1 k1 d1
  refine row_then (descend rfl fit layout (hc 0) cap d1) rfl ?_
  intro b w0 a0 c0 k0 d0
  obtain ⟨pos,_,_,⟨idx,hi,key,win⟩,_⟩ := d0.out
  obtain ⟨t,kt,ct,hkt,hct,st,pt,_,val,ptr,mem⟩ :=
    Carry.run (l := 0) (q := w0.pair) (hc 0).carryCoreAt (hc 0).carry02At tailR rfl carry pos hi (fun _ => key) win.pair d0.digest
  have lastRun := work range total cap d2 d1 d0 pt val ptr mem
  refine (SimRun.steps_then st lastRun).conseq (by omega) ?_
  rintro _ _ _ ⟨z,⟨bound,out⟩,_,rfl⟩ _
  exact ⟨Nat.add_le_add hct bound,out⟩

open Retry (WinAt heap recordAt wins)

structure Held (l : Fin 3) (gd : GoodDigest) (win : Selected) (active : Active)
    (s : MachineState) (ptr : Word) : Prop where
  record : ∃ k < 26, ptr = w (recordAt l k) ∧ WinAt s l k (htTree l gd.pos.nat) win
  trace : Fold91.Trace.Recorded (Winner.layer l) (gd.pos.leafAt l) active s
  valid : Range.Valid active

variable {r : Fin 3} {win : Selected} {active : Active} {ptr : Word}

theorem Held.keep (h : Held r gd win active s ptr)
    (slab : ∀ a : Word, SFit.activeBase r ≤ a.toNat → a.toNat < SFit.activeBase (r.val+1) →
      t.getMem a = s.getMem a)
    (cells : ∀ k < 26, ∀ a : Word, (heap r k ≤ a.toNat ∧ a.toNat < heap r k+8*Release.words r) ∨
      (recordAt r k ≤ a.toNat ∧ a.toNat < recordAt r k+256) → t.getMem a = s.getMem a) :
    Held r gd win active t ptr := by
  obtain ⟨⟨k,hk,eq,h⟩,trace,valid⟩ := h
  obtain ⟨_,sep,up,_,_,len⟩ := Store.bounds r hk
  have key (d : Nat) (hd : d ≤ 22) :
      Retry.cell t (recordAt r k+8*d) = Retry.cell s (recordAt r k+8*d) := by
    apply cells k hk
    rw [bv_ofNat_toNat_of_lt (by omega)]
    right; omega
  refine ⟨⟨k,hk,eq,h.bound,(key 0 (by decide)).trans h.key,?_,h.size,
    fun j hj => ⟨(h.digit j hj).1,(key (1+j) (by omega)).trans (h.digit j hj).2⟩⟩,
    FreshRows.recorded_keep slab trace,valid⟩
  refine Release.pair (a := heap r k) (b := heap r k) (s := s) (by omega) ?_ h.pair
  intro d hd
  apply cells k hk
  rw [bv_ofNat_toNat_of_lt (by omega)]
  left; omega

theorem upper_frame (hr : l.val < r.val) (hk : n < 26) {m : Nat} (hm : m < 26)
    (a : Word) (ha : (heap r m ≤ a.toNat ∧ a.toNat < heap r m+8*Release.words r) ∨
      (recordAt r m ≤ a.toNat ∧ a.toNat < recordAt r m+256)) :
    ∀ x ∈ Store.frame l n, a.toNat < x.1 ∨ x.2 ≤ a.toNat := by
  have range (d : Fin 3) (k : Nat) :
      Retry.base k ≤ heap d k ∧ heap d k + 8*Release.words d ≤ Retry.base k + 0x20000 := by
    fin_cases d <;> simp [heap,Release.words,htHeight]
  have low := range r m
  have new := range l n
  have sep : heap l n + 8*Release.words l ≤ heap r m ∨
      heap r m + 8*Release.words r ≤ heap l n := by
    rcases lt_trichotomy m n with lt | eq | gt
    · have := Retry.separate lt
      unfold Retry.base SFit.retry at *
      omega
    · subst m
      fin_cases l <;> fin_cases r <;> first | contradiction | simp [heap,Release.words,htHeight]
    · have := Retry.separate gt
      unfold Retry.base SFit.retry at *
      omega
  simp [Store.frame,Store.count]
  unfold recordAt Retry.base SFit.retry at ha low new ⊢
  omega

variable {cost : ExecCost} {w' : Selected} {act : Active} {c : PrefixCache}

theorem Done.upper (h : Done p l gd sk msg top x fuel i j cache s t (some (w',act,c)) cost)
    (hr : l.val < r.val) (hn : (wins l cache.wins).length < 26)
    (old : Held r gd win active s ptr) : Held r gd win active t ptr := by
  have a := FreshRows.slab_room l
  have b := FreshRows.slab_room r
  have ne : l.val ≠ 3 := by omega
  apply old.keep
  · intro z lo hi
    have order : SFit.activeBase (l.val+1) ≤ SFit.activeBase r := by
      fin_cases l <;> fin_cases r <;> first | contradiction | decide
    obtain ⟨ll,lr,_,_⟩ := Store.bounds l hn
    apply h.mem
    simp [frame,Store.effects,FreshRows.workFrame,SFit.treeFrame,ne,FreshRows.searchFrame,
      Store.frame,Store.count]
    omega
  · intro k hk z hz
    obtain ⟨ll,lr,lim,_⟩ := Store.bounds r hk
    have fr := upper_frame hr hn hk z hz
    apply h.mem
    simp only [Store.effects,List.forall_mem_append]
    refine ⟨?_,⟨?_,?_⟩,fr⟩ <;>
      simp [frame,FreshRows.workFrame,SFit.treeFrame,ne,FreshRows.searchFrame] <;> omega

theorem Done.own (h : Done p l gd sk msg top x fuel i j cache s t (some (w',act,c)) cost) :
    Held l gd w' act t (t.getReg .x20) := ⟨h.out.2.2.2.1,h.out.2.2.2.2,h.valid _ _ _ rfl⟩

theorem Done.slot_keep (h : Done p 0 gd sk msg top x fuel i j cache s t (some (w',act,c)) cost)
    (hn : (wins 0 cache.wins).length < 26) :
    t.getMem (Carry.slot 2) = s.getMem (Carry.slot 2) := by
  obtain ⟨ll,lr,_,_⟩ := Store.bounds 0 hn
  apply h.mem
  simp [frame,Store.effects,FreshRows.workFrame,SFit.treeFrame,FreshRows.searchFrame,
    SFit.activeBase,Store.frame,Store.count,Carry.slot,w] at *
  omega

theorem Held.final (h : Held r gd win active s ptr)
    (mem : ∀ a, a ≠ 0x1a038 → a ≠ Carry.slot 0 → t.getMem a = s.getMem a) :
    Held r gd win active t ptr := by
  have := FreshRows.slab_room r
  apply h.keep
  · intro a lo hi
    apply mem <;> rintro rfl <;> fin_cases r <;> revert lo <;> decide
  · intro k hk a ha
    obtain ⟨ll,lr,_,_⟩ := Store.bounds r hk
    apply mem <;> rintro rfl <;> simp [Carry.slot,w] at ha <;> omega

structure Input (p : Parts) (gd : GoodDigest) (sk : SecretKey) (msg : Message) (top : Scheme.Top)
    (x : BitVec 256) (fuel i j : Nat) (c : PrefixCache)
    (w2 w1 w0 : Selected) (a2 a1 a0 : Active) (t : MachineState) : Prop where
  pc : t.pc = 0x51d0
  saved : Resume.Saved p t sk msg top x fuel i j gd.pos
  pending : Resume.Pending t j c
  digest : DigMem t gd
  two : Held 2 gd w2 a2 t (t.getMem (Carry.slot 2))
  one : Held 1 gd w1 a1 t (t.getMem (Carry.slot 1))
  zero : Held 0 gd w0 a0 t (t.getMem (Carry.slot 0))
  carry : t.getMem 0x1a038 = w (auth0Strip 0 (sibling gd.pos 0 w0.pair)).2

def Suffix (p : Parts) : Prop :=
  ∀ {sk msg top x fuel i j gd c w2 w1 w0 a2 a1 a0 t},
    CacheRange top.cache → i+fuel = M_FTS → j ≤ REJ_CAP →
    Input p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t →
    SimRun p.image t (last sk top x i gd c w2 w1 w0 a2 a1 a0) left
      (post p gd sk msg top x fuel i j remaining)

theorem finish_of_suffix (fit : p.Fits) (work : Suffix p) : Finish p := by
  intro sk msg top x fuel i j gd w2 w1 w0 a2 a1 a0 s u v b t cache c2 c1 c0 k2 k1 k0
    range total cap d2 d1 d0 pt val ptr mem
  have cap' : j ≤ 25 := cap
  have n1 : (wins 1 c2.wins).length < 26 := lt_of_le_of_lt (d2.out.2.2.1 1 (by decide)) (by omega)
  have n0 : (wins 0 c1.wins).length < 26 := lt_of_le_of_lt (d1.out.2.2.1 0 (by decide)) (by omega)
  have old := d0.out.2.1
  have slot : (Carry.slot 0).toNat = 0x1a048 := rfl
  have low : (0x1a038 : Word).toNat = 0x1a038 := rfl
  refine work range total cap ⟨pt,d0.checkpoint.keep fit ?_,⟨old.prefixAt.keep ?_,old.one,old.zero⟩,
    Winner.digest_keep d0.digest ?_,?_,?_,?_,val⟩
  · intro a ha
    apply mem <;> rintro rfl <;> omega
  · intro a ha
    apply mem <;> intro e <;> apply congrArg BitVec.toNat at e <;>
      rw [bv_ofNat_toNat_of_lt (by omega)] at e <;> omega
  · intro a lo hi
    apply mem <;> rintro rfl <;> omega
  · rw [mem _ (by decide) (by decide),d0.slot_keep n0]
    change Held 2 gd w2 a2 t (v.getMem (Carry.slot (parent 1)))
    rw [d1.slot]
    exact (d0.upper (by decide) n0 (d1.upper (by decide) n1 d2.own)).final mem
  · rw [mem _ (by decide) (by decide)]
    change Held 1 gd w1 a1 t (b.getMem (Carry.slot (parent 0)))
    rw [d0.slot]
    exact (d0.upper (by decide) n0 d1.own).final mem
  · rw [ptr]
    exact d0.own.final mem

open ShrincsGolfCandidate.S2795 (Node)
open ShrincsGolfCandidate.S2795.Wire (wireHWots)
open ShrincsGolfCandidate.S2795.Scheme (hQuery)

def askFts (gd : GoodDigest) (y : Option (FtsOut × List Nat)) :
    OracleComp HashSpec (Option (FtsOut × List Nat)) :=
  match y with
  | none => pure none
  | some (f,_) => do
    let _ ← hQuery (wireHWots 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) 0 f.top.1 f.top.2)
    pure y

theorem fts_again (U : WordFn) (seed : BitVec 128) (gd : GoodDigest) (sib : Node) :
    ftsOfferU (againU U) seed gd sib = ftsOfferU U seed gd sib >>= askFts gd := by
  simp only [ftsOfferU,againU,bind_assoc]
  refine bind_congr fun ⟨tops,g,eds⟩ => bind_congr fun r => ?_
  rcases r with _ | ⟨q,a⟩
  · simp only [pure_bind]; rfl
  · simp only [pure_bind,bind_assoc,upCtx,if_true]; rfl

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row
