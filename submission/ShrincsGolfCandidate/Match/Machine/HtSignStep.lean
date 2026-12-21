-- Modified 2026-12-21 (Yukon, S4b: four runs identical in the three Row blocks (carry residue+save, setup tag/stack, the driver's carry and tree-word loads, the stage tail) become calls to one shared copy at 0x4c00; the rows are packed from 0x47ac and the image end's `setup` and `carryCode` (49 words) move into the freed words at 0x4c98; signer 21844 -> 21648 bytes; ours): Carry: `rcode` (rows) calls `tailCode` (0x4c00) and `rrun`, `save_regs`; Row: `setup` = `setupA` + call to `sBody` (0x4c20) + shift; `subs`; `body` takes the moved words; start/mid/next/exit/go/hit/miss and offset tables for the packed rows (entry = mid + 24, hit/miss at entry + 252/256, tag entry + 176); `launch_run` 13 steps; `prepare` k <= 43, c <= 58; budget/charge +4.
-- Modified 2026-12-21 (Yukon, S4a: the four layer drivers share one NTT front and one scatter routine (132 -> 81 words); the image's last 38 words (twins tail, walk enter/return block, twins words 0..20) move into the freed words at 0x3888, the twins check's three far branches through jumps at 0x3920; signer 21996 -> 21844 bytes; ours): `go` and `exit` re-encoded for the layer drivers at 0x3780/0x37bc and exits at `Starts.pc l 56`.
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
def clen (l : Fin 4) : Nat := plen l + 23

theorem parent_length (l : Fin 4) : (parent l).length = plen l := by fin_cases l <;> rfl

shrincs_block parent0 := symRun {} (parent 0) 0x1000#64 4
shrincs_block parent1 := symRun {} (parent 1) 0x1000#64 5
shrincs_block parent2 := symRun {} (parent 2) 0x1000#64 5
shrincs_block parent3 := symRun {} (parent 3) 0x1000#64 3

def index (l : Fin 4) : List (BitVec 32) :=
  [0x000012b7,
   ![0x0e82b303,0x0f02b303,0x0f82b303,0x1002b303] l,
   ![0x20033393,0x3c033393,0x20033393,0x13833393] l,
   ![0x20000293,0x3e000293,0x20000293,0x19c00293] l,
   0x025383b3,
   ![0x00038393,0x02038393,0x00038393,0x06438393] l,
   0x00730333,
   0x00134313,
   0x00531313,
   0x00650533]

shrincs_block index0 := symRun {} (index 0) 0x1000#64 10
shrincs_block index1 := symRun {} (index 1) 0x1000#64 10
shrincs_block index2 := symRun {} (index 2) 0x1000#64 10
shrincs_block index3 := symRun {} (index 3) 0x1000#64 10

def limbs (l : Fin 4) : List (BitVec 32) :=
  [0x00053683,
   0x00853703,
   ![0x0000b337,0x0000e337,0x0000b337,0x0000d337] l,
   ![0x7e030313,0xdb730313,0x7e030313,0x76330313] l,
   ![0x000053b7,0x0000a3b7,0x000053b7,0x0000a3b7] l,
   ![0x94038393,0x0fe38393,0x94038393,0x30138393] l]

shrincs_block limbs0 := symRun {} (limbs 0) 0x1000#64 6
shrincs_block limbs1 := symRun {} (limbs 1) 0x1000#64 6
shrincs_block limbs2 := symRun {} (limbs 2) 0x1000#64 6
shrincs_block limbs3 := symRun {} (limbs 3) 0x1000#64 6

def save : List (BitVec 32) := [0x0001a2b7,0x02e2bc23]
shrincs_block saveBlock := symRun {} save 0x1000#64 2

def code (l : Fin 4) := parent l ++ (index l ++ (limbs l ++ (Sr.residueCode ++ save)))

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

theorem index_run (hc : CodeAt im pc (index l)) (hp : s.pc = pc)
    (ptr : s.getReg .x10 = w (base l i)) {lf : Nat} (hl : lf < htN l)
    (leaf : s.getMem (0x10e0 + w (8+8*l.val)) = w lf) :
    ∃ t, Steps im s 10 13 t ∧ t.pc = pc+40 ∧ t.getReg .x10 = addr l i lf ∧
      ∀ a, t.getMem a = s.getMem a := by
  have eq := address l lf hl
  let v := s.getMem (0x10e0 + w (8+8*l.val))
  have dest : s.getReg .x10 + (((v + ((if v.ult (w (htDeep l)) then 1#64 else 0#64) *
      w (htN l) + w (2^htHeight l - htN l))) ^^^ 1#64) <<< 5) = addr l i lf := by
    unfold v
    rw [leaf,eq,ptr]; rfl
  rw [← BitVec.add_assoc v] at dest
  unfold v at dest
  fin_cases l <;> dsimp only at dest
  · exact ⟨_,symRun_reloc index0 rfl hc s hp (by simp only [Result.obligs,index0.res,Oblig.all]),
      bv_reloc_pc0 pc 40,by rw [show w (2^htHeight 0 - htN 0) = 0#64 from rfl,BitVec.add_zero] at dest; exact dest,fun _ => rfl⟩
  · exact ⟨_,symRun_reloc index1 rfl hc s hp (by simp only [Result.obligs,index1.res,Oblig.all]),
      bv_reloc_pc0 pc 40,dest,fun _ => rfl⟩
  · exact ⟨_,symRun_reloc index2 rfl hc s hp (by simp only [Result.obligs,index2.res,Oblig.all]),
      bv_reloc_pc0 pc 40,by rw [show w (2^htHeight 2 - htN 2) = 0#64 from rfl,BitVec.add_zero] at dest; exact dest,fun _ => rfl⟩
  · exact ⟨_,symRun_reloc index3 rfl hc s hp (by simp only [Result.obligs,index3.res,Oblig.all]),
      bv_reloc_pc0 pc 40,dest,fun _ => rfl⟩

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

theorem limbs_run (hc : CodeAt im pc (limbs l)) (hp : s.pc = pc)
    {lf : Nat} (hi : i < 26) (hl : lf < htN l) (ptr : s.getReg .x10 = addr l i lf)
    {v : Node} (lo : s.getMem (addr l i lf) = nodeLo0 v)
    (high : s.getMem (addr l i lf+8) = nodeLo1 v) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = pc+24 ∧ t.getReg .x13 = nodeLo0 v ∧
      t.getReg .x14 = nodeLo1 v ∧ (t.getReg .x6).toNat = htCarryT l ∧
      (t.getReg .x7).toNat = 2^64 % htCarryT l ∧ ∀ a, t.getMem a = s.getMem a := by
  have ok : accessValid (s.getReg .x10) 8 = true ∧ accessValid (s.getReg .x10+8) 8 = true := by
    have := room l hi hl
    rw [ptr,addr,w,w,bv_ofNat_add,show (8 : Word) = w 8 from rfl,w,bv_ofNat_add]
    constructor <;> apply accessValid_of_align8 <;> omega
  rw [← ptr] at lo high
  have const : (w (htCarryT l)).toNat = htCarryT l ∧ (w (2^64 % htCarryT l)).toNat = 2^64 % htCarryT l := by fin_cases l <;> decide
  fin_cases l
  · exact ⟨_,symRun_reloc limbs0 rfl hc s hp (by
        simp only [Result.obligs,limbs0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BitVec.add_zero]; exact ok.symm),
      bv_reloc_pc0 pc 24,(by simp only [SymState.toState_getReg,limbs0.res,RegFile.get,E.eval]; exact lo),high,const.1,const.2,fun _ => rfl⟩
  · exact ⟨_,symRun_reloc limbs1 rfl hc s hp (by
        simp only [Result.obligs,limbs1.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BitVec.add_zero]; exact ok.symm),
      bv_reloc_pc0 pc 24,(by simp only [SymState.toState_getReg,limbs1.res,RegFile.get,E.eval]; exact lo),high,const.1,const.2,fun _ => rfl⟩
  · exact ⟨_,symRun_reloc limbs2 rfl hc s hp (by
        simp only [Result.obligs,limbs2.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BitVec.add_zero]; exact ok.symm),
      bv_reloc_pc0 pc 24,(by simp only [SymState.toState_getReg,limbs2.res,RegFile.get,E.eval]; exact lo),high,const.1,const.2,fun _ => rfl⟩
  · exact ⟨_,symRun_reloc limbs3 rfl hc s hp (by
        simp only [Result.obligs,limbs3.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BitVec.add_zero]; exact ok.symm),
      bv_reloc_pc0 pc 24,(by simp only [SymState.toState_getReg,limbs3.res,RegFile.get,E.eval]; exact lo),high,const.1,const.2,fun _ => rfl⟩

theorem save_run (hc : CodeAt im pc save) (hp : s.pc = pc) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = pc+8 ∧ t.getMem 0x1a038 = s.getReg .x14 ∧
      ∀ a, a ≠ 0x1a038 → t.getMem a = s.getMem a := by
  exact ⟨_,symRun_reloc saveBlock rfl hc s hp (by simp only [Result.obligs,saveBlock.res,Oblig.all]),
    bv_reloc_pc0 pc 8,rfl,fun a h => by
      simp [SymState.toState_getMem,saveBlock.res,memEval,Addr.eval,E.eval,show a ≠ 0x1a038#64 from h]⟩

/-- Yukon S4b: `save_run` with the registers it keeps. -/
theorem save_regs (hc : CodeAt im pc save) (hp : s.pc = pc) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = pc+8 ∧ t.getMem 0x1a038 = s.getReg .x14 ∧
      (∀ a, a ≠ 0x1a038 → t.getMem a = s.getMem a) ∧ RegsPreserved [.x5] s t := by
  exact ⟨_,symRun_reloc saveBlock rfl hc s hp (by simp only [Result.obligs,saveBlock.res,Oblig.all]),
    bv_reloc_pc0 pc 8,rfl,fun a h => by
      simp [SymState.toState_getMem,saveBlock.res,memEval,Addr.eval,E.eval,show a ≠ 0x1a038#64 from h],
    SymState.regsPreserved rfl s _⟩

theorem length (l : Fin 4) : (code l).length = clen l := by fin_cases l <;> rfl

theorem end_pc (pc : Word) (l : Fin 4) : pc+w (4*plen l)+40+24+20+8 = pc+w (4*clen l) := by
  simp only [BitVec.add_assoc]; congr 1; fin_cases l <;> rfl

theorem run (hc : CodeAt im pc (code l)) (hp : s.pc = pc)
    (hi : i < 26) (key : l.val ≠ 3 → s.getReg .x20 = w (Retry.recordAt l i))
    (pair : PairAt s (w (base l i)) (htShape l) q) (dg : DigMem s gd) :
    ∃ t k c, k ≤ 28 ∧ c ≤ 43 ∧ Steps im s k c t ∧ t.pc = pc+w (4*clen l) ∧
      t.getMem 0x1a038 = w (auth0Strip l (sibling gd.pos l q)).2 ∧
      t.getMem (slot l) = s.getReg .x20 ∧
      ∀ a, a ≠ 0x1a038 → a ≠ slot l → t.getMem a = s.getMem a := by
  obtain ⟨p,r⟩ := split_code hc
  rw [Fold91.next,parent_length] at r
  change CodeAt im (pc+w (4*plen l)) _ at r
  obtain ⟨idx,r⟩ := split_code r
  change CodeAt im (pc+w (4*plen l)+40) _ at r
  obtain ⟨limb,r⟩ := split_code r
  change CodeAt im (pc+w (4*plen l)+40+24) _ at r
  obtain ⟨rd,sv⟩ := split_code r
  have lf := HtS.leaf_bound gd.pos l.isLt
  have slotBound : 0x1a048 ≤ (slot l).toNat ∧ (slot l).toNat ≤ 0x1a060 := by
    fin_cases l <;> decide
  obtain ⟨a,sa,pa,ptr,spill,ma⟩ := parent_run p hp hi key
  obtain ⟨b,ab,pb,bptr,mb⟩ := index_run idx pa ptr lf ((ma _ (by fin_cases l <;> decide)).trans
    (dg.leaf l l.isLt))
  obtain ⟨sib,hv⟩ := HtS.sibling_mem gd.pos l.isLt pair
  have sep := room l hi lf
  have away (k : Nat) (hk : k ≤ 8) :
      addr l i (gd.pos.leafAt l) + w k ≠ slot l := by
    unfold addr w
    unfold Ne
    rw [bv_ofNat_add,bv_ofNat_add,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt
      (by unfold MEMORY_BYTES at sep; omega)]
    omega
  obtain ⟨c,bc,pc',lo,high,hd,hk,mc⟩ := limbs_run limb pb hi lf bptr
    ((mb _).trans ((ma _ (by simpa using away 0 (by decide))).trans sib.1))
    ((mb _).trans ((ma _ (away 8 le_rfl)).trans sib.2.1))
  have cap : 0 < htCarryT l ∧ htCarryT l ≤ 2^20 := by fin_cases l <;> decide
  obtain ⟨d,cd,pd,val,_,md⟩ := Sr.residue_run rd c pc' _ _ cap.1 cap.2 (.inl hv) lo high hd hk
  obtain ⟨t,dt,pt,carry,mt⟩ := save_run sv pd
  have hpl : plen l ≤ 5 := by fin_cases l <;> decide
  refine ⟨_,_,_,by omega,by omega,(((sa.trans ab).trans bc).trans cd).trans dt,?_,?_,?_,?_⟩
  · change t.pc = pc+w (4*plen l)+40+24+20+8 at pt
    rw [pt,end_pc]
  · rw [carry,← BitVec.toNat_inj,val,w,bv_ofNat_toNat_of_lt (by
      exact lt_of_lt_of_le (Nat.mod_lt _ cap.1) (by omega))]
    rfl
  · rw [mt _ (by fin_cases l <;> decide),md,mc,mb,spill]
  · intro x hx hy
    rw [mt _ hx,md,mc,mb,ma _ hy]

/-- Yukon S4b: the rows' carry code calls the shared residue/save tail (`tailCode`, at 0x4c00) instead of holding
its own copy; `code 0` (the top carry at 0x5164) keeps its copy. -/
def call (l : Fin 4) : BitVec 32 := ![0x00000013#32,0x120000ef#32,0x294000ef#32,0x408000ef#32] l
def rcode (l : Fin 4) := parent l ++ (index l ++ (limbs l ++ [call l]))
def tailCode : List (BitVec 32) := Sr.residueCode ++ (save ++ [0x00008067#32])

theorem rlength (l : Fin 4) : (rcode l).length = plen l + 17 := by fin_cases l <;> rfl

theorem rrun (hc : CodeAt im pc (rcode l)) (ht : CodeAt im 0x4c00 tailCode)
    (place : ShrincsGolfCandidate.S2795.Machine.Img.CallAt im (pc+w (4*plen l)+40+24) 0x4c00) (hp : s.pc = pc)
    (hi : i < 26) (key : l.val ≠ 3 → s.getReg .x20 = w (Retry.recordAt l i))
    (pair : PairAt s (w (base l i)) (htShape l) q) (dg : DigMem s gd) :
    ∃ t k c, k ≤ 30 ∧ c ≤ 45 ∧ Steps im s k c t ∧ t.pc = pc+w (4*(plen l+17)) ∧
      t.getMem 0x1a038 = w (auth0Strip l (sibling gd.pos l q)).2 ∧
      t.getMem (slot l) = s.getReg .x20 ∧
      ∀ a, a ≠ 0x1a038 → a ≠ slot l → t.getMem a = s.getMem a := by
  obtain ⟨p,r⟩ := split_code hc
  rw [Fold91.next,parent_length] at r
  change CodeAt im (pc+w (4*plen l)) _ at r
  obtain ⟨idx,r⟩ := split_code r
  change CodeAt im (pc+w (4*plen l)+40) _ at r
  obtain ⟨limb,_⟩ := split_code r
  obtain ⟨rd,sv⟩ := split_code ht
  change CodeAt im (0x4c00+20) _ at sv
  obtain ⟨sv,rt⟩ := split_code sv
  have lf := HtS.leaf_bound gd.pos l.isLt
  have slotBound : 0x1a048 ≤ (slot l).toNat ∧ (slot l).toNat ≤ 0x1a060 := by
    fin_cases l <;> decide
  obtain ⟨a,sa,pa,ptr,spill,ma⟩ := parent_run p hp hi key
  obtain ⟨b,ab,pb,bptr,mb⟩ := index_run idx pa ptr lf ((ma _ (by fin_cases l <;> decide)).trans
    (dg.leaf l l.isLt))
  obtain ⟨sib,hv⟩ := HtS.sibling_mem gd.pos l.isLt pair
  have sep := room l hi lf
  have away (k : Nat) (hk : k ≤ 8) :
      addr l i (gd.pos.leafAt l) + w k ≠ slot l := by
    unfold addr w
    unfold Ne
    rw [bv_ofNat_add,bv_ofNat_add,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt
      (by unfold MEMORY_BYTES at sep; omega)]
    omega
  obtain ⟨c,bc,pc',lo,high,hd,hk,mc⟩ := limbs_run limb pb hi lf bptr
    ((mb _).trans ((ma _ (by simpa using away 0 (by decide))).trans sib.1))
    ((mb _).trans ((ma _ (away 8 le_rfl)).trans sib.2.1))
  obtain ⟨c1,cc1,pc1,ra1,rr1,mc1⟩ := ShrincsGolfCandidate.S2795.Machine.TreeT.call_step place c pc'
  have cap : 0 < htCarryT l ∧ htCarryT l ≤ 2^20 := by fin_cases l <;> decide
  obtain ⟨d,cd,pd,val,rd',md⟩ := Sr.residue_run rd c1 pc1 _ _ cap.1 cap.2 (.inl hv)
    ((rr1 _ (by decide)).trans lo) ((rr1 _ (by decide)).trans high)
    (by rw [rr1 .x6 (by decide)]; exact hd) (by rw [rr1 .x7 (by decide)]; exact hk)
  obtain ⟨e,de,pe,carry,me,re'⟩ := save_regs sv pd
  have re : e.getReg .x1 = d.getReg .x1 := re' _ (by decide)
  have back := Steps.of_ret rt 0 rfl e (by rw [pe]; rfl)
  have x1 : e.getReg .x1 &&& ~~~1#64 = pc+w (4*plen l)+40+24+4#64 := by
    rw [re,rd' .x1 (by decide)]; exact ra1
  rw [x1] at back
  have hpl : plen l ≤ 5 := by fin_cases l <;> decide
  refine ⟨_,_,_,by omega,by omega,((((sa.trans ab).trans bc).trans cc1).trans cd).trans (de.trans back),?_,?_,?_,?_⟩
  · change pc+w (4*plen l)+40+24+4#64 = _
    simp only [BitVec.add_assoc]; congr 1; fin_cases l <;> rfl
  · change e.getMem 0x1a038 = _
    rw [carry,← BitVec.toNat_inj,val,w,bv_ofNat_toNat_of_lt (by
      exact lt_of_lt_of_le (Nat.mod_lt _ cap.1) (by omega))]
    rfl
  · change e.getMem (slot l) = _
    rw [me _ (by fin_cases l <;> decide),md,mc1,mc,mb,spill]
  · intro x hx hy
    change e.getMem x = _
    rw [me _ hx,md,mc1,mc,mb,ma _ hy]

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

def start (l : Fin 3) : Word := ![0x4a8c,0x4918,0x47ac] l
def parent (l : Fin 3) : Fin 4 := ⟨l.val+1,by omega⟩
/-- Yukon R3A: the pc after row l's carry code; Yukon S4b: start l + 4 * (plen + 17). -/
def mid (l : Fin 3) : Word := ![0x4ae4,0x4970,0x47fc] l
def entry (l : Fin 3) := mid l + 24
def exit (l : Fin 3) : BitVec 32 := ![0x3800106f,0x1d00106f,0x0200106f] l
def go (l : Fin 3) : BitVec 32 := ![0xc4dfe06f,0xdfdfe06f,0xfadfe06f] l
def hit (l : Fin 3) : BitVec 32 := if l.val = 0 then 0x56c0006f else 0x0080006f
def miss (l : Fin 3) : BitVec 32 := ![0xab9ff06f,0xc49ff06f,0xdd5ff06f] l
def next (l : Fin 3) : Word := ![0x5164,0x4a8c,0x4918] l

/-- Yukon S4b: the setup's six layer-independent words (tag store, stack and tree-word loads) are the shared `sBody`
at 0x4c20, reached by `jal x1`. -/
def setupA (l : Fin 3) : List (BitVec 32) :=
  [0x0001a2b7,0x00005337,![0xbac30313,0xa3830313,0x8c430313] l]
def callS (l : Fin 3) : BitVec 32 := ![0x130000ef,0x2a4000ef,0x418000ef] l
def offS (l : Fin 3) : BitVec 21 := ![0x130#21,0x2a4#21,0x418#21] l
def shift (l : Fin 3) : BitVec 32 := ![0x00995913,0x01395913,0x01c95913] l
def setup (l : Fin 3) : List (BitVec 32) := setupA l ++ ([callS l] ++ [shift l])
def sHead : List (BitVec 32) := [0x0462b023,0x00fe01b7,0x5f018193,0x00fa0137,0x00001337,0x0e033903]
def sBody : List (BitVec 32) := sHead ++ [0x00008067#32]

def code (l : Fin 3) := Carry.rcode (parent l) ++ (setup l ++ ([go l] ++
    (Store.stage l ++ ([hit l] ++ [miss l]))))

def scanRankCode : List (BitVec 32) :=
  [0x00093503#32,0x00000593#32,0x00066303#32,0x02050063#32,0x00466383#32,0x00460613#32,
   0x00638463#32,0x00158593#32,0x00038313#32,0xfff50513#32,0xfe0514e3#32,0x000f8067#32]

theorem scanRankCode_length : scanRankCode.length = 12 := rfl

/-- Yukon S4b: the rows' shared subroutines at 0x4c00 (carry tail, setup, driver args, stage tail). -/
def subs : List (BitVec 32) := Carry.tailCode ++ (sBody ++ (FreshRows.dBody ++ Store.aBody))

theorem subs_length : subs.length = 38 := rfl

/-- Yukon S4b: `moved` (49 words, the image end's `setup` and `carryCode`) follows the subroutines at 0x4c98. -/
def body (moved : List (BitVec 32)) := code 2 ++ (code 1 ++ (code 0 ++ (subs ++ (moved ++ (Winner.helpers ++
    (scanRankCode ++ (DpBoot.embedded ++ (Store.shared ++ Carry.code 0))))))))

def rlen (l : Fin 3) : Nat := ![93,93,91] l

theorem mid_eq (l : Fin 3) : start l + w (4*(Carry.plen (parent l)+17)) = mid l := by fin_cases l <;> rfl

theorem length (l : Fin 3) : (code l).length = rlen l := by
  simp only [code,List.length_append,Carry.rlength,(Store.lengths l).1]
  fin_cases l <;> rfl

theorem body_length {moved : List (BitVec 32)} (h : moved.length = 49) : (body moved).length = 649 := by
  simp only [body,List.length_append,length,subs_length,h,Winner.helpers_length,scanRankCode_length,
    DpBoot.embedded_length,(Store.lengths 0).2,Carry.length]
  all_goals decide

shrincs_block setupA0 := symRun {} (setupA 0) 0x1000#64 3
shrincs_block setupA1 := symRun {} (setupA 1) 0x1000#64 3
shrincs_block setupA2 := symRun {} (setupA 2) 0x1000#64 3
shrincs_block sBlock := symRun { noAlias := true } sHead 0x4c20#64 6
shrincs_block shift0 := symRun {} [shift 0] 0x1000#64 1
shrincs_block shift1 := symRun {} [shift 1] 0x1000#64 1
shrincs_block shift2 := symRun {} [shift 2] 0x1000#64 1

variable {l : Fin 3} {p : Parts} {s t : MachineState} {gd : GoodDigest}
    {cache : PrefixCache} {sk : SecretKey} {msg : Message} {top : Scheme.Top}
    {x : BitVec 256} {fuel i j n : Nat} {q : VT × VT}

structure Layout (p : Parts) : Prop where
  extra : p.extra = []
  yes : p.win = 0x2410206f
  no : p.fail = 0x6210206f
  back : p.exit = exit

theorem data_addr (fit : p.Fits) (layout : Layout p) : dataBase p.runtime = 0xfe05f0 := by
  have eq := (Link.linked (Link.conversions p.body) _ (p.data_fit fit).1 (p.data_fit fit).2).2.2.2.1
  change dataBase p.runtime + 74624 + (p.extra ++ Sr.UO.Retry.Lower.books).length = 0xff35b0 at eq
  rw [List.length_append,layout.extra,List.length_nil,Sr.UO.Retry.Lower.books_length] at eq
  omega

structure At (p : Parts) (l : Fin 3) : Prop where
  carry : CodeAt p.image (start l) (Carry.rcode (parent l))
  args : CodeAt p.image (mid l) (setup l)
  launch : CodeAt p.image (mid l+20) [go l]
  linked : Store.Linked p (entry l) 0x5110 l
  yes : CodeAt p.image (entry l+252) [hit l]
  no : CodeAt p.image (entry l+256) [miss l]
  /-- Yukon S4b: the shared carry tail and setup words. -/
  tail : CodeAt p.image 0x4c00 Carry.tailCode
  sub : CodeAt p.image 0x4c20 sBody

theorem placed (h : Layout p) (hc : CodeAt p.image (start l) (code l))
    (helpers : CodeAt p.image 0x4d5c Winner.helpers)
    (sh : CodeAt p.image 0x5110 Store.shared) (hs : CodeAt p.image 0x4c00 subs) : At p l := by
  obtain ⟨c,r⟩ := split_code hc
  rw [Fold91.next,Carry.rlength] at r
  change CodeAt p.image (start l+w (4*(Carry.plen (parent l)+17))) _ at r
  rw [mid_eq] at r
  obtain ⟨a,r⟩ := split_code r
  change CodeAt p.image (mid l+20) _ at r
  obtain ⟨g,r⟩ := split_code r
  change CodeAt p.image (mid l+20+4) _ at r
  rw [BitVec.add_assoc] at r
  obtain ⟨stage,r⟩ := split_code r
  rw [Fold91.next,(Store.lengths l).1] at r
  change CodeAt p.image (entry l+252) _ at r
  obtain ⟨yes,no⟩ := split_code r
  change CodeAt p.image (entry l+252+4) _ at no
  rw [BitVec.add_assoc] at no
  obtain ⟨tl,r⟩ := split_code hs
  change CodeAt p.image 0x4c20 _ at r
  obtain ⟨sb,r⟩ := split_code r
  change CodeAt p.image 0x4c3c _ at r
  obtain ⟨db,ab⟩ := split_code r
  change CodeAt p.image 0x4c50 _ at ab
  have hitPC : entry l + 68 = Winner.callPC l false := by fin_cases l <;> rfl
  have freshPC : entry l + 88 = Winner.callPC l true := by fin_cases l <;> rfl
  have dAt : FreshRows.DAt p.image (entry l+120) l := ⟨db,by fin_cases l <;> rfl,by fin_cases l <;> rfl⟩
  have aAt : Store.AAt p.image (entry l+176) l := ⟨ab,by fin_cases l <;> rfl,by fin_cases l <;> rfl⟩
  refine ⟨c,a,g,Store.linked helpers hitPC freshPC stage sh ?_ ?_ ?_ dAt aAt,yes,no,tl,sb⟩
  · rw [h.yes]; exact ⟨0x2a40,rfl,rfl⟩
  · rw [h.no]; exact ⟨0x2e20,rfl,rfl⟩
  · rw [h.back]
    exact ⟨![0x1380,0x11d0,0x1020] l,by fin_cases l <;> rfl,by fin_cases l <;> rfl⟩

theorem scan_and_embedded_at {im : Image} {moved : List (BitVec 32)} (hm : moved.length = 49)
    (hc : CodeAt im 0x47ac (body moved)) :
    CodeAt im 0x4e38 scanRankCode ∧ CodeAt im 0x4e68 DpBoot.embedded := by
  obtain ⟨_,r⟩ := split_code hc
  rw [Fold91.next,length] at r
  change CodeAt im 0x4918 _ at r
  obtain ⟨_,r⟩ := split_code r
  rw [Fold91.next,length] at r
  change CodeAt im 0x4a8c _ at r
  obtain ⟨_,r⟩ := split_code r
  rw [Fold91.next,length] at r
  change CodeAt im 0x4c00 _ at r
  obtain ⟨_,r⟩ := split_code r
  rw [Fold91.next,subs_length] at r
  change CodeAt im 0x4c98 _ at r
  obtain ⟨_,r⟩ := split_code r
  rw [Fold91.next,hm] at r
  change CodeAt im 0x4d5c _ at r
  obtain ⟨_,r⟩ := split_code r
  rw [Fold91.next,Winner.helpers_length] at r
  change CodeAt im 0x4e38 _ at r
  obtain ⟨scan,r⟩ := split_code r
  rw [Fold91.next,scanRankCode_length] at r
  change CodeAt im 0x4e68 _ at r
  exact ⟨scan,(split_code r).1⟩

theorem linked (h : Layout p) {moved : List (BitVec 32)} (hm : moved.length = 49)
    (hc : CodeAt p.image 0x47ac (body moved)) :
    (∀ k, At p k) ∧ CodeAt p.image 0x5164 (Carry.code 0) ∧ CodeAt p.image 0x4c98 moved := by
  obtain ⟨a,r⟩ := split_code hc
  rw [Fold91.next,length] at r
  change CodeAt p.image 0x4918 _ at r
  obtain ⟨b,r⟩ := split_code r
  rw [Fold91.next,length] at r
  change CodeAt p.image 0x4a8c _ at r
  obtain ⟨c,r⟩ := split_code r
  rw [Fold91.next,length] at r
  change CodeAt p.image 0x4c00 _ at r
  obtain ⟨hs,r⟩ := split_code r
  rw [Fold91.next,subs_length] at r
  change CodeAt p.image 0x4c98 _ at r
  obtain ⟨mv,r⟩ := split_code r
  rw [Fold91.next,hm] at r
  change CodeAt p.image 0x4d5c _ at r
  obtain ⟨helpers,r⟩ := split_code r
  rw [Fold91.next,Winner.helpers_length] at r
  change CodeAt p.image 0x4e38 _ at r
  obtain ⟨_,r⟩ := split_code r
  rw [Fold91.next,scanRankCode_length] at r
  change CodeAt p.image 0x4e68 _ at r
  obtain ⟨_,r⟩ := split_code r
  rw [Fold91.next,DpBoot.embedded_length] at r
  change CodeAt p.image 0x5110 _ at r
  obtain ⟨sh,f⟩ := split_code r
  refine ⟨fun k => placed h ?_ helpers sh hs,f,mv⟩
  fin_cases k
  · exact c
  · exact b
  · exact a

theorem launch_run (fit : p.Fits) (layout : Layout p) (hc : At p l)
    (hp : s.pc = mid l) (pos : s.getMem 0x10e0 = w gd.pos.nat) :
    ∃ t, Steps p.image s 13 13 t ∧ t.pc = Starts.pc (Winner.layer l) ∧
      t.getReg .x3 = w (dataBase p.runtime) ∧ t.getReg .x18 = w (htTree l gd.pos.nat) ∧
      t.getMem 0x1a040 = entry l+176 ∧ ∀ a, a ≠ 0x1a040 → t.getMem a = s.getMem a := by
  have tr : s.getMem 0x10e0 >>> (htBitOffset l + htHeight l) = w (htTree l gd.pos.nat) := by
    rw [pos,w,bv_shr_ofNat_eq _ _ (Short.pos_lt gd.pos)]; rfl
  have pre : ∃ t, Steps p.image s 12 12 t ∧ t.pc = mid l+20 ∧
      t.getReg .x3 = w 0xfe05f0 ∧ t.getReg .x18 = w (htTree l gd.pos.nat) ∧
      t.getMem 0x1a040 = entry l+176 ∧ ∀ a, a ≠ 0x1a040 → t.getMem a = s.getMem a := by
    obtain ⟨ha,r⟩ := split_code hc.args
    change CodeAt p.image (mid l+12) _ at r
    obtain ⟨hj,hsf⟩ := split_code r
    change CodeAt p.image (mid l+12+4) _ at hsf
    rw [BitVec.add_assoc] at hsf
    obtain ⟨hsh,hr⟩ := split_code hc.sub
    change CodeAt p.image (0x4c20+24) _ at hr
    fin_cases l
    · have sa := symRun_reloc setupA0 rfl ha s hp (by simp only [Result.obligs,setupA0.res,Oblig.all])
      have pa : (setupA0.res.st.toState s (E.eval s setupA0.res.pc + (mid 0 - 4096#64))).pc = mid 0+12 := by
        rw [SymState.toState_pc]; exact bv_reloc_pc0 _ 12
      set a := setupA0.res.st.toState s (E.eval s setupA0.res.pc + (mid 0 - 4096#64)) with ha'
      have fj := (CodeAt.fetch_at hj 0 (callS 0) rfl a (by rw [pa]; exact (BitVec.add_zero _).symm)).trans
        (rfl : decodeInstruction (callS 0) = some (.base (.JAL .x1 0x130#21)))
      have sb := Steps.of_jal_ra fj
      set b := (a.setReg .x1 (a.pc + 4#64)).setPC (a.pc + signExtend21 0x130#21) with hb'
      have pb : b.pc = 0x4c20 := by rw [hb']; change a.pc + signExtend21 0x130#21 = _; rw [pa]; rfl
      have sc := symRun_sound sBlock hsh b pb (by
        simp only [Result.obligs,sBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
        rw [hb',ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.jal_getReg_ne _ _ _ (by decide),ha',
          SymState.toState_getReg]
        simp only [setupA0.res,RegFile.get,E.eval]; decide)
      set c := sBlock.res.toState b with hc'
      have back := Steps.of_ret hr 0 rfl c (by rw [hc',Result.toState_pc]; rfl)
      have x1 : c.getReg .x1 &&& ~~~1#64 = mid 0+16 := by
        rw [hc',Result.toState_getReg]
        change (a.pc + 4#64) &&& ~~~1#64 = _; rw [pa]; rfl
      rw [x1] at back
      set d := c.setPC (mid 0+16) with hd'
      have se := symRun_reloc shift0 rfl hsf d (by rw [hd']; rfl) (by simp only [Result.obligs,shift0.res,Oblig.all])
      refine ⟨_,((sa.trans sb).trans sc).trans (back.trans se),?_,rfl,?_,rfl,fun q hq => ?_⟩
      · rw [SymState.toState_pc]; exact bv_reloc_pc0 _ 4
      · exact tr
      · change (sBlock.res.toState b).getMem q = s.getMem q
        have x5 : b.getReg .x5 = 0x1a000#64 := by
          rw [hb',ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.jal_getReg_ne _ _ _ (by decide),ha',
            SymState.toState_getReg]
          simp only [setupA0.res,RegFile.get,E.eval]; try decide
        have mb : b.getMem q = s.getMem q := by
          rw [hb',ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.jal_getMem]; rfl
        simp [SymState.toState_getMem,sBlock.res,memEval,Addr.eval,E.eval,x5,mb,show q ≠ 0x1a040#64 from hq]
    · have sa := symRun_reloc setupA1 rfl ha s hp (by simp only [Result.obligs,setupA1.res,Oblig.all])
      have pa : (setupA1.res.st.toState s (E.eval s setupA1.res.pc + (mid 1 - 4096#64))).pc = mid 1+12 := by
        rw [SymState.toState_pc]; exact bv_reloc_pc0 _ 12
      set a := setupA1.res.st.toState s (E.eval s setupA1.res.pc + (mid 1 - 4096#64)) with ha'
      have fj := (CodeAt.fetch_at hj 0 (callS 1) rfl a (by rw [pa]; exact (BitVec.add_zero _).symm)).trans
        (rfl : decodeInstruction (callS 1) = some (.base (.JAL .x1 0x2a4#21)))
      have sb := Steps.of_jal_ra fj
      set b := (a.setReg .x1 (a.pc + 4#64)).setPC (a.pc + signExtend21 0x2a4#21) with hb'
      have pb : b.pc = 0x4c20 := by rw [hb']; change a.pc + signExtend21 0x2a4#21 = _; rw [pa]; rfl
      have sc := symRun_sound sBlock hsh b pb (by
        simp only [Result.obligs,sBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
        rw [hb',ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.jal_getReg_ne _ _ _ (by decide),ha',
          SymState.toState_getReg]
        simp only [setupA1.res,RegFile.get,E.eval]; decide)
      set c := sBlock.res.toState b with hc'
      have back := Steps.of_ret hr 0 rfl c (by rw [hc',Result.toState_pc]; rfl)
      have x1 : c.getReg .x1 &&& ~~~1#64 = mid 1+16 := by
        rw [hc',Result.toState_getReg]
        change (a.pc + 4#64) &&& ~~~1#64 = _; rw [pa]; rfl
      rw [x1] at back
      set d := c.setPC (mid 1+16) with hd'
      have se := symRun_reloc shift1 rfl hsf d (by rw [hd']; rfl) (by simp only [Result.obligs,shift1.res,Oblig.all])
      refine ⟨_,((sa.trans sb).trans sc).trans (back.trans se),?_,rfl,?_,rfl,fun q hq => ?_⟩
      · rw [SymState.toState_pc]; exact bv_reloc_pc0 _ 4
      · exact tr
      · change (sBlock.res.toState b).getMem q = s.getMem q
        have x5 : b.getReg .x5 = 0x1a000#64 := by
          rw [hb',ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.jal_getReg_ne _ _ _ (by decide),ha',
            SymState.toState_getReg]
          simp only [setupA1.res,RegFile.get,E.eval]; try decide
        have mb : b.getMem q = s.getMem q := by
          rw [hb',ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.jal_getMem]; rfl
        simp [SymState.toState_getMem,sBlock.res,memEval,Addr.eval,E.eval,x5,mb,show q ≠ 0x1a040#64 from hq]
    · have sa := symRun_reloc setupA2 rfl ha s hp (by simp only [Result.obligs,setupA2.res,Oblig.all])
      have pa : (setupA2.res.st.toState s (E.eval s setupA2.res.pc + (mid 2 - 4096#64))).pc = mid 2+12 := by
        rw [SymState.toState_pc]; exact bv_reloc_pc0 _ 12
      set a := setupA2.res.st.toState s (E.eval s setupA2.res.pc + (mid 2 - 4096#64)) with ha'
      have fj := (CodeAt.fetch_at hj 0 (callS 2) rfl a (by rw [pa]; exact (BitVec.add_zero _).symm)).trans
        (rfl : decodeInstruction (callS 2) = some (.base (.JAL .x1 0x418#21)))
      have sb := Steps.of_jal_ra fj
      set b := (a.setReg .x1 (a.pc + 4#64)).setPC (a.pc + signExtend21 0x418#21) with hb'
      have pb : b.pc = 0x4c20 := by rw [hb']; change a.pc + signExtend21 0x418#21 = _; rw [pa]; rfl
      have sc := symRun_sound sBlock hsh b pb (by
        simp only [Result.obligs,sBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
        rw [hb',ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.jal_getReg_ne _ _ _ (by decide),ha',
          SymState.toState_getReg]
        simp only [setupA2.res,RegFile.get,E.eval]; decide)
      set c := sBlock.res.toState b with hc'
      have back := Steps.of_ret hr 0 rfl c (by rw [hc',Result.toState_pc]; rfl)
      have x1 : c.getReg .x1 &&& ~~~1#64 = mid 2+16 := by
        rw [hc',Result.toState_getReg]
        change (a.pc + 4#64) &&& ~~~1#64 = _; rw [pa]; rfl
      rw [x1] at back
      set d := c.setPC (mid 2+16) with hd'
      have se := symRun_reloc shift2 rfl hsf d (by rw [hd']; rfl) (by simp only [Result.obligs,shift2.res,Oblig.all])
      refine ⟨_,((sa.trans sb).trans sc).trans (back.trans se),?_,rfl,?_,rfl,fun q hq => ?_⟩
      · rw [SymState.toState_pc]; exact bv_reloc_pc0 _ 4
      · exact tr
      · change (sBlock.res.toState b).getMem q = s.getMem q
        have x5 : b.getReg .x5 = 0x1a000#64 := by
          rw [hb',ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.jal_getReg_ne _ _ _ (by decide),ha',
            SymState.toState_getReg]
          simp only [setupA2.res,RegFile.get,E.eval]; try decide
        have mb : b.getMem q = s.getMem q := by
          rw [hb',ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.jal_getMem]; rfl
        simp [SymState.toState_getMem,sBlock.res,memEval,Addr.eval,E.eval,x5,mb,show q ≠ 0x1a040#64 from hq]
  obtain ⟨t,st,pt,gp,tree,tag,mem⟩ := pre
  rw [data_addr fit layout]
  exact ⟨_,st.trans (Sr.UO.Retry.jump hc.launch (![0x1fec4c,0x1fedfc,0x1fefac] l)
    (by fin_cases l <;> rfl) pt),by fin_cases l <;> rfl,gp,tree,tag,mem⟩

def frame (l : Fin 3) : List (Nat × Nat) :=
  [(0x1a038,0x1a048),(0x1a048+8*(l.val+1),0x1a050+8*(l.val+1))]

theorem prepare (fit : p.Fits) (layout : Layout p) (hc : At p l)
    (hp : s.pc = start l) (hn : n < 26)
    (key : (parent l).val ≠ 3 → s.getReg .x20 = w (Retry.recordAt (l.val+1) n))
    (pair : PairAt s (w (Carry.base (parent l) n)) (htShape (l.val+1)) q) (dg : DigMem s gd) :
    ∃ t k c, k ≤ 43 ∧ c ≤ 58 ∧ Steps p.image s k c t ∧ t.pc = Starts.pc (Winner.layer l) ∧
      t.getReg .x3 = w (dataBase p.runtime) ∧ t.getReg .x18 = w (htTree l gd.pos.nat) ∧
      t.getMem 0x1a040 = entry l+176 ∧
      t.getMem 0x1a038 = w (auth0Strip (l.val+1) (sibling gd.pos (l.val+1) q)).2 ∧
      t.getMem (Carry.slot (parent l)) = s.getReg .x20 ∧ MemEqOutside (frame l) s t := by
  have place : ShrincsGolfCandidate.S2795.Machine.Img.CallAt p.image
      (start l+w (4*Carry.plen (parent l))+40+24) 0x4c00 := by
    have c1 := CodeAt.sub hc.carry (Carry.plen (parent l)+16) 1 (by rw [Carry.rlength]; try omega)
    fin_cases l
    · exact ⟨_,_,c1,rfl,rfl⟩
    · exact ⟨_,_,c1,rfl,rfl⟩
    · exact ⟨_,_,c1,rfl,rfl⟩
  obtain ⟨b,kb,cb,hkb,hcb,sb,pb,carry,slot,mb⟩ := Carry.rrun hc.carry hc.tail place hp hn key pair dg
  obtain ⟨t,bt,pt,base,tr,tag,mt⟩ := launch_run (gd := gd) fit layout hc (pb.trans (mid_eq l))
    ((mb _ (by decide) (by fin_cases l <;> decide)).trans dg.pos)
  refine ⟨_,_,_,by omega,by omega,sb.trans bt,pt,base,tr,tag,(mt _ (by decide)).trans carry,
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
    have step := Sr.UO.Retry.jump hc.no (![0x1ffab8,0x1ffc48,0x1ffdd4] l)
      (by fin_cases l <;> rfl) out.1
    have eq : entry l+256 + signExtend21 (![0x1ffab8,0x1ffc48,0x1ffdd4] l) = endPC l none :=
      by fin_cases l <;> rfl
    rwa [eq] at step
  | some z =>
    obtain ⟨win,a,c⟩ := z
    have step := Sr.UO.Retry.jump hc.yes (![1388,8,8] l) (by fin_cases l <;> rfl) out.1
    have eq : entry l+252 + signExtend21 (![1388,8,8] l) = endPC l (some (win,a,c)) :=
      by fin_cases l <;> rfl
    rwa [eq] at step

def budget (l : Fin 3) := 43 + Store.budget l + 1
def charge (l : Fin 3) := SFit.fresh l + Sr.UO.Retry.Lower.price (Winner.layer l) + 59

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
  obtain ⟨b,kb,cb,hkb,hcb,sb,pb,gp,tr,tag,carry,slot,mem⟩ := prepare fit layout hc hp hn key pair dg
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
  have call := Store.signTree_run fit hc.linked cap pb gp tr tag checkpoint dg' live _ carry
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

def left := SG_TRY - 732 - budget 2 - budget 1 - budget 0 - 28
def remaining := SG_TRY - 732 - charge 2 - charge 1 - charge 0 - 43

theorem prices : budget 2+(budget 1+(budget 0+(28+left))) ≤ SG_TRY-732 ∧
    charge 2+(charge 1+(charge 0+(43+remaining))) ≤ SG_TRY-732 := by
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
    (carry : CodeAt p.image 0x5164 (Carry.code 0)) (work : Finish p) :
    Resume.Trees p 0x4334 := by
  intro sk msg top x fuel i j cache s gd range total cap hp sv pref dig _ _ fail
  have ready : Store.Ready s j 2 cache :=
    ⟨Resume.Pending.start pref cap,fun k hk => (pref.win k (by omega)).1⟩
  have first := run (gd := gd) (q := top.pair) fit layout (hc 2) cap hp (by decide : 0 < 26)
    (fun h => False.elim (h rfl)) sv.heap sv dig ready
  unfold signAttemptS
  rw [if_neg (by simp [fail])]
  refine SimRun.conseq (P₁ := post p gd sk msg top x (fuel+1) i j
    (charge 2+(charge 1+(charge 0+(43+remaining))))) ?_ prices.1
    (fun _ _ _ h _ => ⟨h.1.trans prices.2,h.2⟩)
  refine row_then first rfl ?_
  intro u w2 a2 c2 k2 d2
  refine row_then (descend rfl fit layout (hc 1) cap d2) rfl ?_
  intro v w1 a1 c1 k1 d1
  refine row_then (descend rfl fit layout (hc 0) cap d1) rfl ?_
  intro b w0 a0 c0 k0 d0
  obtain ⟨pos,_,_,⟨idx,hi,key,win⟩,_⟩ := d0.out
  obtain ⟨t,kt,ct,hkt,hct,st,pt,val,ptr,mem⟩ :=
    Carry.run (q := w0.pair) carry pos hi (fun _ => key) win.pair d0.digest
  have lastRun := work range total cap d2 d1 d0 (pt.trans (by decide)) val ptr mem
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
