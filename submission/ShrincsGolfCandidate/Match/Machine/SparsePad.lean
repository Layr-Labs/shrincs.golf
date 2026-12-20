-- Modified 2026-12-18 (Yukon, R-e: one walk copy, chains block in the lower search's old walk words; idea: RKursatV, submission 9f8877ef): signer 26188 bytes, total 43841 (92 words fewer).
-- Modified 2026-12-18 (Yukon, merge M: hashsmasher420's gen-in-holes from PR 1017 (submission dff842df) on ty-perbole's PR 1016 (1faf5c68)): `fail_at` checks the hole condition by `rfl`. This file is the PR 1017 version, unchanged.
-- Modified 2026-12-17 (Yukon, gen in holes on PR 1008): `fail_at` checks the hole condition by `rfl` (its block mentions `p`).
-- Modified 2026-12-16. Call the shared leaf initializer and relink the fresh-row loop.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.SparseCycle
import ShrincsGolfCandidate.Match.BudCode


namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Store
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open Ntt.Pass (w)
open Retry
open Starts (Parts)
open Winner (layer)
open Fold91 (split_code)
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

theorem off_acc (c : Ctx) (A : Judge) (k : Nat) (l r : PSt) : ∀ ps n j, PathInv (fun y => ∀ p a, y = .inl (some (p, a)) → A a = true) (offP c A k l r ps n j)
  | [], n, j => by rw [offP]; exact fun p a h => by cases h
  | q :: ps, n, j => by
    rw [offP]
    intro a
    change PathInv _ (if A a then pure (.inl (some (q, a))) else if A.stop j a || n == 1 then pure (.inl none) else offP c A k l r ps (n - 1) (A.left j a))
    by_cases h : A a = true
    · rw [if_pos h]; intro p b e; cases e; exact h
    · rw [if_neg h]
      split_ifs
      · exact fun p b e => by cases e
      · exact off_acc c A k l r ps _ _

theorem rest_acc (h : HalfP) (A : Judge) :
    PathInv (fun y => ∀ p a, y = some (p, a) → A a = true) (restUP h) :=
  fun _ _ e => by cases e

theorem try_acc (c : Ctx) (A : Judge) (b : Nat) (tl tr : Tr) (k : Nat) : ∀ f n j h, PathInv (fun y => ∀ p a, y = some (p, a) → A a = true) (tryP c A b tl tr k f n j h)
  | 0, _, _, _ => fun p a e => by cases e
  | f + 1, n, j, h => by
    rw [tryP]
    refine (Out.all _).bind fun x _ => ?_
    obtain ⟨ok, h⟩ := x
    cases ok
    · exact rest_acc h A
    · refine (off_acc c A k _ _ _ n j).bind fun z hz => ?_
      rcases z with (_ | ⟨p, a⟩) | ⟨n', j'⟩
      · exact fun p a e => by cases e
      · change ∀ p' a', (if h.l.twins || h.r.twins then none else some ((h.l.pick p.1, h.r.pick p.2), a)) = some (p', a') → A a' = true
        intro p' a' e
        split_ifs at e
        cases e; exact hz _ _ rfl
      · exact try_acc c A b tl tr k f n' j' _

theorem full_acc (c : Ctx) (A : Judge) : ∀ t k, PathInv (fun y => ∀ p a, y = some (p, a) → A a = true) (fullUP c A t k)
  | .tip _, _ => fun p a e => by cases e
  | .join b n tl tr, k => try_acc c A b tl tr k _ _ _ _

theorem treeU_inv (seed : BitVec 128) (l tree opn tr lf cr : Nat) :
    PathInv (fun r => ∀ q a, r.top = some (q, a) →
      accU (skipOK (l + 1)) (l + 1) cr a = true) (htTreeU fullUP seed l tree opn tr lf cr) :=
  (Out.all _).bind fun _ _ => (full_acc _ _ _ _).bind fun _ h => h

theorem acc_word {l cr : Nat} {a : BitVec 256} (hl : l < 4) (h : accU (skipOK l) l cr a = true) : WotsOK l ((decodeHWotsTarget l cr a).getD []) := by
  change (decodeHWotsTarget l cr a).any (skipOK l) = true at h
  cases e : decodeHWotsTarget l cr a with
  | none => rw [e] at h; cases h
  | some ds => exact target_ok hl e


theorem valid (seed : BitVec 128) (l tree opn tr lf cr : Nat) (hl : l < 3) :
    PathInv (fun r => ∀ q a, r.top = some (q,a) →
      WotsOK (l+1) ((decodeHWotsTarget (l+1) cr a).getD []))
      (htTreeU (againU fullUP) seed l tree opn tr lf cr) := by
  rw [FreshRows.tree_again]
  refine (treeU_inv seed l tree opn tr lf cr).bind ?_
  intro r h
  unfold FreshRows.askTop
  split
  · exact fun q a e => acc_word (by omega) (h q a e)
  · exact (Out.all _).bind fun _ _ q a e => acc_word (by omega) (h q a e)

variable {im : Image} {pc : Word} {s t : MachineState} {gd : GoodDigest}
    {cache : PrefixCache} {l : Fin 3} {j i n tree : Nat} {win : Selected}

def count (l : Nat) := 0x18040 + 8*l

def moveCode7 : List (BitVec 32) :=
  [0x00053383#32,0x0075b023#32,0x00850513#32,0x00858593#32,0xfec518e3#32]
shrincs_block move7Block := symRun {} moveCode7 0x1000#64 5
abbrev cl7 := [Reg.x7,.x10,.x11]

theorem turn7 {a b n : Nat} (hc : CodeAt im pc moveCode7) (hp : s.pc = pc)
    (x : s.getReg .x10 = w a) (y : s.getReg .x11 = w b)
    {d : Nat} (z : s.getReg .x12 = w d) (aa : a%8 = 0) (ba : b%8 = 0)
    (len : a+8 ≤ d) (lo : d ≤ MEMORY_BYTES) (hi : b+8 ≤ MEMORY_BYTES) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = (if a+8 = d then pc+20 else pc) ∧
      t.getReg .x10 = w (a+8) ∧ t.getReg .x11 = w (b+8) ∧ cell t b = cell s a ∧
      RegsPreserved cl7 s t ∧ MemEqOutside [(b,b+8)] s t := by
  have _ := n
  have bound : MEMORY_BYTES = 2^24 := rfl
  have e : s.getReg .x10 + 8#64 = w (a+8) := by rw [x]; exact bv_ofNat_add _ 8
  have f : s.getReg .x11 + 8#64 = w (b+8) := by rw [y]; exact bv_ofNat_add _ 8
  refine ⟨_,symRun_reloc move7Block rfl hc s hp ?_,?_,e,f,?_,SymState.regsPreserved rfl s _,?_⟩
  · simp only [Result.obligs,move7Block.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,x,y,
      BitVec.add_zero]
    constructor <;> apply accessValid_of_nat <;>
      rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  · have eq : w (a+8) = w d ↔ a+8 = d := by
      rw [← BitVec.toNat_inj,w,w,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
    simp only [SymState.toState_pc,move7Block.res,E.eval,BinOp.eval,CmpOp.eval,e,z,bne_iff_ne,ne_eq,eq]
    by_cases h : a+8 = d
    · rw [if_neg (by simp [h]),if_pos h]; exact bv_reloc_pc0 pc 20
    · rw [if_pos h,if_neg h]; simp
  · simp [cell,SymState.toState_getMem,move7Block.res,memEval,Addr.eval,E.eval,x,y]
  · apply SymState.memEqOutside
    intro k hk addr out
    simp [move7Block.res] at hk
    subst hk
    simp only [Addr.eval,E.eval,y,BitVec.add_zero]
    simp only [List.forall_mem_singleton] at out
    rintro rfl
    rw [bv_ofNat_toNat_of_lt (by omega)] at out
    omega

theorem move7_run {a b n : Nat} (hc : CodeAt im pc moveCode7) (hp : s.pc = pc) (len : 0 < n)
    (x : s.getReg .x10 = w a) (y : s.getReg .x11 = w b)
    (z : s.getReg .x12 = w (a+8*n)) (aa : a%8 = 0) (ba : b%8 = 0)
    (sep : a+8*n ≤ b ∨ b+8*n ≤ a) (lo : a+8*n ≤ MEMORY_BYTES) (hi : b+8*n ≤ MEMORY_BYTES) :
    ∃ t, Steps im s (5*n) (5*n) t ∧ t.pc = pc+20 ∧
      RegsPreserved cl7 s t ∧ MemEqOutside [(b,b+8*n)] s t ∧ Release.Copied s t a b n := by
  induction n generalizing a b s with
  | zero => omega
  | succ n ih =>
    obtain ⟨u,su,pos,src,dst,get,reg,mem⟩ := turn7 (n := n) hc hp x y z aa ba (by omega) lo (by omega)
    by_cases h : n = 0
    · subst n
      rw [if_pos (by omega)] at pos
      refine ⟨_,su,pos,reg,mem,fun k hk => ?_⟩
      obtain rfl : k = 0 := by omega
      exact get
    rw [if_neg (by omega)] at pos
    obtain ⟨v,uv,pv,rv,mv,cp⟩ := ih pos (by omega) src dst
      (by rw [reg _ (by decide),z]; congr 1; omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show 5*(n+1) = 5+5*n by omega]
    refine ⟨_,su.trans uv,pv,reg.trans rv (by decide) (by decide),?_,?_⟩
    · intro p out
      simp only [List.forall_mem_singleton] at out
      rw [mv p (by simp; omega),mem p (by simp; omega)]
    · unfold MEMORY_BYTES at hi lo
      rintro (_|k) hk
      · change cell v b = cell s a
        have same : cell v b = cell u b := mv _ (by simp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        exact same.trans get
      · have step := cp k (by omega)
        rw [show b+8*(k+1) = b+8+8*k by omega,show a+8*(k+1) = a+8+8*k by omega]
        refine step.trans (mem _ ?_)
        simp; rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem save_retry7 {l i : Nat} {q : VT × VT} (hi : i ≤ REJ_CAP) (hl : l < 3)
    (hc : CodeAt im pc moveCode7) (hp : s.pc = pc)
    (src : s.getReg .x10 = 0x60000) (dst : s.getReg .x11 = w (Retry.heap l i))
    (stop : s.getReg .x12 = w (0x60000+8*Release.words l)) (h : PairAt s 0x60000 (htShape l) q) :
    ∃ t, Steps im s (5*Release.words l) (5*Release.words l) t ∧ t.pc = pc+20 ∧
      RegsPreserved cl7 s t ∧ MemEqOutside [(Retry.heap l i,Retry.heap l i+8*Release.words l)] s t ∧
      PairAt t (w (Retry.heap l i)) (htShape l) q := by
  obtain ⟨low,al,_⟩ := Release.retry_room hi hl
  have bound : 0 < Release.words l ∧ Release.words l ≤ 8192 := by interval_cases l <;> decide
  have up : Retry.heap l i + 8*Release.words l ≤ MEMORY_BYTES := by
    change i ≤ 25 at hi
    unfold Retry.heap Retry.base SFit.retry MEMORY_BYTES
    split_ifs <;> omega
  obtain ⟨t,run,pos,regs,fr,cp⟩ := move7_run (a := 0x60000) hc hp bound.1 src dst stop
    (by decide) al (Or.inl (by omega)) (by unfold MEMORY_BYTES; omega) up
  exact ⟨_,run,pos,regs,fr,Release.pair (by omega) cp h⟩

def postStubPC (l : Fin 3) : Word := ![0x4f14#64, 0x4af4#64, 0x4aa4#64] l
def postStub (l : Fin 3) : List (BitVec 32) :=
  ![[0x00000513#32, 0xdb1ff06f#32],
    [0x00100513#32, 0x1d00006f#32],
    [0x00200513#32, 0x2200006f#32]] l
def failHopPC (l : Fin 3) : Word := postStubPC l + 8
def failHop (l : Fin 3) : BitVec 32 := ![0x0080006f#32, 0x2e00006f#32, 0x0080006f#32] l
def missExitPC (l : Fin 3) : Word := ![0x4f24#64, 0x4ddc#64, 0x4ab4#64] l

def postCommon : List (BitVec 32) := [
  0x00050593#32, 0x00359f93#32, 0x00001237#32, 0x0e023903#32, 0x00900313#32, 0x00100393#32,
  0x00759463#32, 0x01300313#32, 0x00200393#32, 0x00759463#32, 0x01c00313#32, 0x00695933#32,
  0x01f20333#32, 0x0e833983#32, 0x00018f37#32, 0x01ff0f33#32, 0x040f3f03#32, 0x000213b7#32,
  0x00ba0fb7#32, 0x00859313#32, 0x006f8fb3#32, 0x027f0333#32, 0x01f30a33#32, 0x00058293#32,
  0x00100393#32, 0x00068637#32, 0x00b805b7#32, 0x00729863#32, 0x00070637#32, 0x00b885b7#32,
  0x0100006f#32, 0x00200393#32, 0x00729463#32, 0x00b985b7#32, 0x006585b3#32, 0x00060537#32,
  0x00018237#32, 0x00329393#32, 0x00720233#32, 0x04020213#32, 0x001f0f13#32, 0x012a3023#32,
  0x01e23023#32, 0x00053383#32, 0x0075b023#32, 0x00850513#32, 0x00858593#32, 0xfec518e3#32,
  0x00100393#32, 0x0b000613#32, 0x00729463#32, 0x0a800613#32, 0x00001537#32, 0x26050513#32,
  0x008a0593#32, 0x00c50633#32, 0x00053383#32, 0x0075b023#32, 0x00850513#32, 0x00858593#32,
  0xfec518e3#32, 0x00100393#32, 0x00728863#32, 0x00200393#32, 0x00728663#32, 0x1540006f#32,
  0x0080006f#32, 0xcddff06f#32
]

theorem postCommon_length : postCommon.length = 68 := rfl

shrincs_block pc0B := symRun {} (postCommon.take 7) 0x4cc8#64 7
shrincs_block pc1B := symRun {} ((postCommon.drop 8).take 2) 0x4ce8#64 2
shrincs_block pc2B := symRun {} ((postCommon.drop 11).take 17) 0x4cf4#64 17
shrincs_block pc2L1B := symRun {} ((postCommon.drop 28).take 3) 0x4d38#64 3
shrincs_block pc2Ne1B := symRun {} ((postCommon.drop 31).take 2) 0x4d44#64 2
shrincs_block pc3B := symRun {} ((postCommon.drop 34).take 9) 0x4d50#64 9
shrincs_block pcDig0B := symRun {} ((postCommon.drop 48).take 3) 0x4d88#64 3
shrincs_block pcDig1B := symRun {} ((postCommon.drop 52).take 4) 0x4d98#64 4
shrincs_block pcExit0B := symRun {} ((postCommon.drop 61).take 2) 0x4dbc#64 2
shrincs_block pcExit1B := symRun {} ((postCommon.drop 63).take 2) 0x4dc4#64 2

private theorem step_addi {pc : Word} {op : BitVec 32} {rd rs : Reg} {imm : BitVec 12}
    (hc : CodeAt im pc [op]) (dec : decodeInstruction op = some (.base (.ADDI rd rs imm)))
    (hp : s.pc = pc) :
    Steps im s 1 1 ((s.setReg rd (s.getReg rs + signExtend12 imm)).setPC (pc + 4)) := by
  have f := (CodeAt.fetch_at hc 0 op rfl s (hp.trans (BitVec.add_zero _).symm)).trans dec
  refine Steps.step f ?_ (Steps.refl _)
  simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hp]

shrincs_block c4d4cB := symRun {} [0x00b985b7#32] 0x4d4c#64 1

private theorem step_jal {pc : Word} {op : BitVec 32} {off : BitVec 21}
    (hc : CodeAt im pc [op]) (dec : decodeInstruction op = some (.base (.JAL .x0 off)))
    (hp : s.pc = pc) :
    Steps im s 1 1 (s.setPC (pc + signExtend21 off)) := by
  simpa only [hp] using Sr.UO.Retry.jump hc off dec hp

theorem postStub_run (hc : CodeAt im (postStubPC l) (postStub l)) (hp : s.pc = postStubPC l) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = 0x4cc8#64 ∧ t.getReg .x10 = w l.val ∧
      ∀ q, t.getMem q = s.getMem q := by
  fin_cases l
  · have c0 : CodeAt im 0x4f14#64 [0x00000513#32] := CodeAt.sub hc 0 1 (by decide)
    have c1 : CodeAt im 0x4f18#64 [0xdb1ff06f#32] := CodeAt.sub hc 1 1 (by decide)
    have s0 := step_addi (rd := .x10) (rs := .x0) (imm := 0) c0 rfl hp
    let u := (s.setReg .x10 (s.getReg .x0 + signExtend12 0)).setPC (0x4f14#64 + 4)
    have s1 := step_jal (s := u) (off := -592) c1 rfl rfl
    exact ⟨_, s0.trans s1, rfl, rfl, fun _ => rfl⟩
  · have c0 : CodeAt im 0x4af4#64 [0x00100513#32] := CodeAt.sub hc 0 1 (by decide)
    have c1 : CodeAt im 0x4af8#64 [0x1d00006f#32] := CodeAt.sub hc 1 1 (by decide)
    have s0 := step_addi (rd := .x10) (rs := .x0) (imm := 1) c0 rfl hp
    let u := (s.setReg .x10 (s.getReg .x0 + signExtend12 1)).setPC (0x4af4#64 + 4)
    have s1 := step_jal (s := u) (off := 464) c1 rfl rfl
    exact ⟨_, s0.trans s1, rfl, rfl, fun _ => rfl⟩
  · have c0 : CodeAt im 0x4aa4#64 [0x00200513#32] := CodeAt.sub hc 0 1 (by decide)
    have c1 : CodeAt im 0x4aa8#64 [0x2200006f#32] := CodeAt.sub hc 1 1 (by decide)
    have s0 := step_addi (rd := .x10) (rs := .x0) (imm := 2) c0 rfl hp
    let u := (s.setReg .x10 (s.getReg .x0 + signExtend12 2)).setPC (0x4aa4#64 + 4)
    have s1 := step_jal (s := u) (off := 544) c1 rfl rfl
    exact ⟨_, s0.trans s1, rfl, rfl, fun _ => rfl⟩

def frame (l n : Nat) : List (Nat × Nat) :=
  [(count l,count l+8),(heap l n,heap l n+8*Release.words l),(recordAt l n,recordAt l n+256)]

theorem bounds (l : Fin 3) (hn : n < 26) :
    0xb80000 ≤ heap l n ∧ heap l n+8*Release.words l ≤ recordAt l n ∧
    recordAt l n+256 ≤ 0xeda000 ∧ recordAt l n % 8 = 0 ∧
    0 < htL (l.val+1) ∧ htL (l.val+1) ≤ 22 := by
  obtain ⟨le,_,_,_,_⟩ := Release.retry_room (i := n) (by change n ≤ 25; omega) l.isLt
  have cap : heap l n + 8*Release.words l ≤ base n + 0x20000 := by
    fin_cases l <;> simp [heap,Release.words,htHeight]
  refine ⟨le,cap.trans (Nat.le_add_right _ _),?_,?_,?_⟩
  · unfold recordAt base SFit.retry; omega
  · unfold recordAt base SFit.retry; omega
  · fin_cases l <;> decide

theorem setup_run (hc : CodeAt im pc (Winner.head l)) : True := trivial


def insert (cache : PrefixCache) (l tree : Nat) (win : Selected) : PrefixCache :=
  {cache with wins := ((l,tree),win) :: cache.wins}

theorem disjoint {k m : Nat} (hk : k < 3) (hm : m < 26) (_hn : n < 26)
    (diff : k ≠ l.val ∨ m < n) (mem : MemEqOutside (frame l n) s t) :
    (∀ d < Release.words k, cell t (heap k m+8*d) = cell s (heap k m+8*d)) ∧
    ∀ d ≤ 22, cell t (recordAt k m+8*d) = cell s (recordAt k m+8*d) := by
  have uk : 8*Release.words k ≤ (if k = 1 then 65536 else 32768) := by
    interval_cases k <;> decide
  have ul : 8*Release.words l ≤ (if l.val = 1 then 65536 else 32768) := by
    fin_cases l <;> decide
  have sep : heap k m + 8*Release.words k ≤ heap l n ∨
      heap l n + 8*Release.words l ≤ heap k m := by
    unfold heap base SFit.retry
    split_ifs at uk ul ⊢ <;> omega
  have space (r i : Nat) (hr : r < 3) :
      base i ≤ heap r i ∧ heap r i + 8*Release.words r ≤ base i+0x20000 := by
    interval_cases r <;> simp [heap,Release.words,htHeight]
  obtain ⟨kl,kh⟩ := space k m hk
  obtain ⟨ll,lh⟩ := space l n l.isLt
  constructor <;> intro d hd <;> apply mem <;>
    simp only [frame,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
      count,recordAt] <;> unfold base SFit.retry at kl kh ll lh ⊢ <;>
    rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega

theorem keep_list {k : Nat} {xs : List (Nat × Selected)} (hk : k < 3)
    (len : xs.length ≤ 26) (hn : n < 26) (diff : k ≠ l.val ∨ xs.length ≤ n)
    (mem : MemEqOutside (frame l n) s t) (h : WinList s k xs) : WinList t k xs := by
  induction xs with
  | nil => trivial
  | cons pair xs ih =>
    obtain ⟨key,sel⟩ := pair
    obtain ⟨a,b⟩ := h
    rw [List.length_cons] at len diff
    obtain ⟨cp,get⟩ := disjoint (m := xs.length) hk (by omega) hn (by omega) mem
    have max : htL (k+1) ≤ 22 := by interval_cases k <;> decide
    exact ⟨⟨a.bound,(get 0 (by decide)).trans a.key,Release.pair (by omega) cp a.pair,
      a.size,fun c hc => ⟨(a.digit c hc).1,(get (1+c) (by omega)).trans (a.digit c hc).2⟩⟩,
      ih (by omega) (by omega) b⟩


def Ready (s : MachineState) (j k : Nat) (cache : PrefixCache) :=
  Resume.Pending s j cache ∧ ∀ l ≤ k, (wins l cache.wins).length ≤ j

theorem commit (a : Ready s j l cache) (cap : j ≤ REJ_CAP)
    (len : n = (wins l cache.wins).length)
    (mem : MemEqOutside (frame l n) s t)
    (num : cell t (count l) = w (n+1)) (h : WinAt t l n tree win) :
    Resume.Pending t j (insert cache l tree win) ∧
      ∀ k < l.val, (wins k (insert cache l tree win).wins).length ≤ j := by
  obtain ⟨⟨old,one,zero⟩,remaining⟩ := a
  have hn : n ≤ j := by rw [len]; exact remaining _ le_rfl
  change j ≤ 25 at cap
  obtain ⟨lo,b,r,_⟩ := bounds l (show n < 26 by omega)
  have keep (d : Nat) (ha : d < count l ∨ count l+8 ≤ d) (hb : d < 0x19000) :
      cell t d = cell s d := by
    apply mem
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp [frame]; omega
  have bad (d : Nat) (low : 0x18100 ≤ d) (high : d ≤ 0x18200) {xs : List Nat}
      (sz : xs.length ≤ j) (ok : BadList s d xs) : BadList t d xs := by
    induction xs with
    | nil => trivial
    | cons x xs ih =>
      rw [List.length_cons] at sz
      exact ⟨ok.1,(keep _ (by unfold count; omega) (by omega)).trans ok.2.1,ih (by omega) ok.2.2⟩
  refine ⟨⟨⟨old.count,?_,?_,⟨old.b1.1,(keep _ ?_ (by decide)).trans old.b1.2.1,
    bad _ (by decide) (by decide) one old.b1.2.2⟩,
    ⟨old.b0.1,(keep _ ?_ (by decide)).trans old.b0.2.1,
    bad _ (by decide) (by decide) zero old.b0.2.2⟩,?_⟩,one,zero⟩,?_⟩
  · intro k hk
    rw [bit,keep _ (by unfold count; omega) (by omega)]; exact old.b3 k hk
  · intro k hk
    rw [bit,keep _ (by unfold count; omega) (by omega)]; exact old.b2 k hk
  · unfold count; omega
  · unfold count; omega
  · intro k hk
    obtain ⟨bound,cnt,list⟩ := old.win k hk
    have prior := keep_list hk (by omega) (by omega : n < 26)
      (by by_cases eq : k = l.val <;> simp [eq,len]) mem list
    by_cases eq : k = l.val
    · subst k
      simp only [insert,wins,if_true,List.length_cons,← len]
      rw [len] at h num hn
      rw [len]
      exact ⟨by omega,num,h,prior⟩
    · simp only [insert,wins,if_neg eq]
      exact ⟨bound,(keep _ (by unfold count; omega) (by omega)).trans cnt,prior⟩
  · intro k hk
    simp only [insert,wins,if_neg (Nat.ne_of_lt hk)]
    exact remaining k (by omega)


def cost (l : Nat) := 45 + 5*Release.words l + 8 + 5*htL (l+1) + 5
def writeCap (l : Fin 3) : Nat := if l.val = 1 then 41200 else 20700

theorem postCommon_run (hc : CodeAt im 0x4cc8#64 postCommon) (hp : s.pc = 0x4cc8#64)
    (r10 : s.getReg .x10 = w l.val) (dg : DigMem s gd) (hn : n < 26)
    (size : cell s (count l) = w n) (a : PairAt s 0x60000 (htShape l) win.pair)
    (ok : WotsOK (l.val+1) win.word) (digitsAt : WDigs s win.word (htL (l.val+1))) :
    ∃ t k cyc, k ≤ cost l ∧ cyc ≤ cost l + 25 ∧ Steps im s k cyc t ∧
      t.pc = Pre.hitExitPC l ∧ t.getReg .x20 = w (recordAt l n) ∧
      MemEqOutside (frame l n) s t ∧ cell t (count l) = w (n+1) ∧
      WinAt t l n (htTree l gd.pos.nat) win := by
  have c0 : CodeAt im 0x4cc8#64 (postCommon.take 7) := CodeAt.sub hc 0 7 (by decide)
  have c_4ce4 : CodeAt im 0x4ce4#64 [0x01300313#32] := CodeAt.sub hc 7 1 (by decide)
  have c1 : CodeAt im 0x4ce8#64 ((postCommon.drop 8).take 2) := CodeAt.sub hc 8 2 (by decide)
  have c_4cf0 : CodeAt im 0x4cf0#64 [0x01c00313#32] := CodeAt.sub hc 10 1 (by decide)
  have c2 : CodeAt im 0x4cf4#64 ((postCommon.drop 11).take 17) := CodeAt.sub hc 11 17 (by decide)
  have c2L1 : CodeAt im 0x4d38#64 ((postCommon.drop 28).take 3) := CodeAt.sub hc 28 3 (by decide)
  have c2Ne1 : CodeAt im 0x4d44#64 ((postCommon.drop 31).take 2) := CodeAt.sub hc 31 2 (by decide)
  have c_4d4c : CodeAt im 0x4d4c#64 [0x00b985b7#32] := CodeAt.sub hc 33 1 (by decide)
  have c3 : CodeAt im 0x4d50#64 ((postCommon.drop 34).take 9) := CodeAt.sub hc 34 9 (by decide)
  have cm1 : CodeAt im 0x4d74#64 moveCode7 := CodeAt.sub hc 43 5 (by decide)
  have cd0 : CodeAt im 0x4d88#64 ((postCommon.drop 48).take 3) := CodeAt.sub hc 48 3 (by decide)
  have c_4d94 : CodeAt im 0x4d94#64 [0x0a800613#32] := CodeAt.sub hc 51 1 (by decide)
  have cd1 : CodeAt im 0x4d98#64 ((postCommon.drop 52).take 4) := CodeAt.sub hc 52 4 (by decide)
  have cm2 : CodeAt im 0x4da8#64 moveCode7 := CodeAt.sub hc 56 5 (by decide)
  have ce0 : CodeAt im 0x4dbc#64 ((postCommon.drop 61).take 2) := CodeAt.sub hc 61 2 (by decide)
  have ce1 : CodeAt im 0x4dc4#64 ((postCommon.drop 63).take 2) := CodeAt.sub hc 63 2 (by decide)
  obtain ⟨lo,sep,hi,al,pos,max⟩ := bounds l hn
  have s0 := symRun_sound pc0B c0 s hp (by simp [Result.obligs, pc0B.res, Oblig.all])
  let u0 := pc0B.res.toState s
  have u0_11 : u0.getReg .x11 = w l.val := r10
  have u0_18 : u0.getReg .x18 = w gd.pos.nat := dg.pos
  have u0_4 : u0.getReg .x4 = w 0x1000 := rfl
  have u0_31 : u0.getReg .x31 = w (8 * l.val) := by
    change s.getReg .x10 <<< 3 = _; rw [r10]; fin_cases l <;> decide
  have mid1 : ∃ u1 k1 c1', k1 ≤ 11 ∧ c1' ≤ 14 ∧ Steps im s k1 c1' u1 ∧ u1.pc = 0x4cf4#64 ∧
      u1.getReg .x11 = w l.val ∧ u1.getReg .x18 = w gd.pos.nat ∧ u1.getReg .x4 = w 0x1000 ∧
      u1.getReg .x31 = w (8 * l.val) ∧ u1.getReg .x6 = w (htBitOffset l.val + htHeight l.val) ∧
      ∀ q, u1.getMem q = s.getMem q := by
    fin_cases l
    · have pu0 : u0.pc = 0x4ce8#64 := by simp [u0, Result.toState, pc0B.res, RegFile.get, E.eval, CmpOp.eval, r10]
      have s1 := symRun_sound pc1B c1 u0 pu0 (by simp [Result.obligs, pc1B.res, Oblig.all])
      let u1 := pc1B.res.toState u0
      have pu1 : u1.pc = 0x4cf4#64 := by simp [u1, Result.toState, pc1B.res, RegFile.get, E.eval, CmpOp.eval, u0_11]; decide
      exact ⟨u1, 9, 9, by decide, by decide, Steps.of_eq (s0.trans s1) rfl (by decide), pu1,
        u0_11, u0_18, u0_4, u0_31, rfl, fun _ => rfl⟩
    · have pu0 : u0.pc = 0x4ce4#64 := by simp [u0, Result.toState, pc0B.res, RegFile.get, E.eval, CmpOp.eval, r10]
      have sa := step_addi c_4ce4 rfl pu0
      let u0' := (u0.setReg .x6 (u0.getReg .x0 + signExtend12 19)).setPC (0x4ce4#64 + 4)
      have s1 := symRun_sound pc1B c1 u0' rfl (by simp [Result.obligs, pc1B.res, Oblig.all])
      let u1 := pc1B.res.toState u0'
      have pu1 : u1.pc = 0x4cf4#64 := by simp [u1, Result.toState, pc1B.res, RegFile.get, E.eval, CmpOp.eval, show u0'.getReg .x11 = w 1 from u0_11]; decide
      exact ⟨u1, 10, 10, by decide, by decide, Steps.of_eq ((s0.trans sa).trans s1) rfl (by decide), pu1,
        u0_11, u0_18, u0_4, u0_31, rfl, fun _ => rfl⟩
    · have pu0 : u0.pc = 0x4ce8#64 := by simp [u0, Result.toState, pc0B.res, RegFile.get, E.eval, CmpOp.eval, r10]; decide
      have s1 := symRun_sound pc1B c1 u0 pu0 (by simp [Result.obligs, pc1B.res, Oblig.all])
      let u1 := pc1B.res.toState u0
      have pu1 : u1.pc = 0x4cf0#64 := by simp [u1, Result.toState, pc1B.res, RegFile.get, E.eval, CmpOp.eval, u0_11]
      have sa := step_addi c_4cf0 rfl pu1
      exact ⟨_, 10, 10, by decide, by decide, Steps.of_eq ((s0.trans s1).trans sa) rfl (by decide), rfl,
        u0_11, u0_18, u0_4, u0_31, rfl, fun _ => rfl⟩
  obtain ⟨u1, k1, c1', hk1, hc1', s1, pu1, r11_1, r18_1, r4_1, r31_1, r6_1, m1⟩ := mid1
  have s2 := symRun_sound pc2B c2 u1 pu1 (by
    simp only [Result.obligs, pc2B.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, r4_1, r31_1]
    fin_cases l <;> decide)
  let u2 := pc2B.res.toState u1
  have ae : (w (8 * l.val) + 98368#64 : Word) = w (count l) := by unfold count; fin_cases l <;> decide
  have aeS : (BinOp.sll.eval (w l.val) 3#64 + 98368#64 : Word) = w (count l) := by unfold count; fin_cases l <;> decide
  have u2_18 : u2.getReg .x18 = w (htTree l gd.pos.nat) := by
    simp only [u2, Result.toState, SymState.toState_getReg, pc2B.res, RegFile.get, E.eval, BinOp.eval, r18_1, r6_1]
    fin_cases l
    · exact bv_shr_ofNat_eq gd.pos.nat 9 (Short.pos_lt gd.pos)
    · exact bv_shr_ofNat_eq gd.pos.nat 19 (Short.pos_lt gd.pos)
    · exact bv_shr_ofNat_eq gd.pos.nat 28 (Short.pos_lt gd.pos)
  have u2_30 : u2.getReg .x30 = w n := by
    simp only [u2, Result.toState, SymState.toState_getReg, pc2B.res, RegFile.get, E.eval, BinOp.eval, r31_1, m1, ae]
    exact size
  have u2_20 : u2.getReg .x20 = w (recordAt l n) := by
    simp only [u2, Result.toState, SymState.toState_getReg, pc2B.res, RegFile.get, E.eval, BinOp.eval, r11_1, r31_1, m1, ae]
    rw [show s.getMem (w (count l)) = w n from size]
    have sh : (w l.val <<< ((8#64).toNat % 64) : Word) = w (256 * l.val) := by fin_cases l <;> decide
    rw [sh, w, w, w, bv_ofNat_mul, bv_ofNat_add, bv_ofNat_add]
    congr 1; unfold recordAt Retry.base SFit.retry; omega
  have u2_5 : u2.getReg .x5 = w l.val := r11_1
  have mid2 : ∃ u3 k3 c3', k3 ≤ 3 ∧ c3' ≤ 3 ∧ Steps im u2 k3 c3' u3 ∧ u3.pc = 0x4d50#64 ∧
      u3.getReg .x5 = w l.val ∧ u3.getReg .x6 = w (n * 0x21000) ∧
      u3.getReg .x11 = w (heap l 0) ∧ u3.getReg .x12 = w (0x60000 + 8 * Release.words l) ∧
      u3.getReg .x18 = w (htTree l gd.pos.nat) ∧ u3.getReg .x20 = w (recordAt l n) ∧
      u3.getReg .x30 = w n ∧ ∀ q, u3.getMem q = s.getMem q := by
    have u2_6' : u2.getReg .x6 = w (n * 0x21000) := by
      simp only [u2, Result.toState, SymState.toState_getReg, pc2B.res, RegFile.get, E.eval, BinOp.eval, r31_1, m1, ae]
      rw [show s.getMem (w (count l)) = w n from size, w, w, bv_ofNat_mul]
    fin_cases l
    · have pu2 : u2.pc = 0x4d44#64 := by simp [u2, Result.toState, pc2B.res, RegFile.get, E.eval, CmpOp.eval, r11_1]
      have s2' := symRun_sound pc2Ne1B c2Ne1 u2 pu2 (by simp [Result.obligs, pc2Ne1B.res, Oblig.all])
      let u3 := pc2Ne1B.res.toState u2
      have pu3 : u3.pc = 0x4d50#64 := by simp [u3, Result.toState, pc2Ne1B.res, RegFile.get, E.eval, CmpOp.eval, u2_5]; decide
      exact ⟨u3, 2, 2, by decide, by decide, s2', pu3, u2_5, u2_6', rfl, rfl, u2_18, u2_20, u2_30, m1⟩
    · have pu2 : u2.pc = 0x4d38#64 := by simp [u2, Result.toState, pc2B.res, RegFile.get, E.eval, CmpOp.eval, r11_1]
      have s2' := symRun_sound pc2L1B c2L1 u2 pu2 (by simp [Result.obligs, pc2L1B.res, Oblig.all])
      exact ⟨_, 3, 3, le_rfl, le_rfl, s2', rfl, u2_5, u2_6', rfl, rfl, u2_18, u2_20, u2_30, m1⟩
    · have pu2 : u2.pc = 0x4d44#64 := by simp [u2, Result.toState, pc2B.res, RegFile.get, E.eval, CmpOp.eval, r11_1]; decide
      have s2' := symRun_sound pc2Ne1B c2Ne1 u2 pu2 (by simp [Result.obligs, pc2Ne1B.res, Oblig.all])
      let u3 := pc2Ne1B.res.toState u2
      have pu3 : u3.pc = 0x4d4c#64 := by simp [u3, Result.toState, pc2Ne1B.res, RegFile.get, E.eval, CmpOp.eval, u2_5]
      have sa := symRun_sound c4d4cB c_4d4c u3 pu3 (by simp [Result.obligs, c4d4cB.res, Oblig.all])
      exact ⟨_, 3, 3, le_rfl, le_rfl, s2'.trans sa, rfl, u2_5, u2_6', rfl, rfl, u2_18, u2_20, u2_30, m1⟩
  obtain ⟨u3, k3, c3', hk3, hc3', s2', pu3, r5_3, r6_3, r11_3, r12_3, r18_3, r20_3, r30_3, m3⟩ := mid2
  have ne : w (recordAt l n) ≠ w (count l) := by
    unfold recordAt Retry.base SFit.retry count
    exact Resume.distinct (by omega) (by omega) (by omega)
  have s3 := symRun_sound pc3B c3 u3 pu3 (by
    simp only [Result.obligs, pc3B.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, r5_3, r20_3, BitVec.add_zero, aeS]
    unfold count recordAt Retry.base SFit.retry
    constructor <;> apply accessValid_of_align8 <;> (try unfold MEMORY_BYTES) <;> omega)
  let u4 := pc3B.res.toState u3
  have u4_src : u4.getReg .x10 = 0x60000 := rfl
  have u4_dst : u4.getReg .x11 = w (heap l n) := by
    change u3.getReg .x11 + u3.getReg .x6 = _
    rw [r11_3, r6_3, w, w, bv_ofNat_add]; congr 1
    fin_cases l <;> (simp only [heap, Retry.base, SFit.retry]; omega)
  have u4_stop : u4.getReg .x12 = w (0x60000 + 8 * Release.words l) := r12_3
  have u4_5 : u4.getReg .x5 = w l.val := r5_3
  have u4_20 : u4.getReg .x20 = w (recordAt l n) := r20_3
  have u4_cnt : cell u4 (count l) = w (n + 1) := by
    simp only [cell, u4, Result.toState, SymState.toState_getMem, pc3B.res, memEval, Addr.eval, E.eval, r5_3, r20_3, r30_3, BitVec.add_zero, aeS, if_true]
    simp only [BinOp.eval, w, bv_ofNat_add]
  have u4_key : cell u4 (recordAt l n) = w (htTree l gd.pos.nat) := by
    simp only [cell, u4, Result.toState, SymState.toState_getMem, pc3B.res, memEval, Addr.eval, E.eval, r5_3, r20_3, r18_3, BitVec.add_zero, aeS, if_neg ne, if_true]
  have u4_mem : ∀ q, q ≠ w (count l) → q ≠ w (recordAt l n) → u4.getMem q = s.getMem q := by
    intro q h1 h2
    simp only [u4, Result.toState, SymState.toState_getMem, pc3B.res, memEval, Addr.eval, E.eval, r5_3, r20_3, BitVec.add_zero, aeS, if_neg h1, if_neg h2]
    exact m3 q
  have orig : PairAt u4 0x60000 (htShape l) win.pair := by
    refine Release.pair (a := 0x60000) (b := 0x60000) (by omega) ?_ a
    have cap : Release.words l ≤ 8192 := by fin_cases l <;> decide
    have countLo : 0x18040 ≤ count l ∧ count l < 0x18058 := by unfold count; omega
    exact fun k hk => u4_mem _ (Resume.distinct (by omega) (by omega) (by omega))
      (Resume.distinct (by omega) (by omega) (by omega))
  obtain ⟨u5, sm1, pu5, r5m, m5, pair5⟩ :=
    save_retry7 (l := l.val) (i := n) (by change n ≤ 25; omega) l.isLt cm1 rfl u4_src u4_dst u4_stop orig
  have r5_5 : u5.getReg .x5 = w l.val := (r5m .x5 (by decide)).trans u4_5
  have r20_5 : u5.getReg .x20 = w (recordAt l n) := (r5m .x20 (by decide)).trans u4_20
  have sd0 := symRun_sound pcDig0B cd0 u5 pu5 (by simp [Result.obligs, pcDig0B.res, Oblig.all])
  let u6a := pcDig0B.res.toState u5
  have midDig : ∃ u6 kd, kd ≤ 4 ∧ Steps im u5 kd kd u6 ∧ u6.pc = 0x4d98#64 ∧
      u6.getReg .x5 = w l.val ∧ u6.getReg .x12 = w (8 * htL (l.val+1)) ∧
      u6.getReg .x20 = w (recordAt l n) ∧ ∀ q, u6.getMem q = u5.getMem q := by
    fin_cases l
    · have pu6a : u6a.pc = 0x4d98#64 := by simp [u6a, Result.toState, pcDig0B.res, RegFile.get, E.eval, CmpOp.eval, r5_5]
      exact ⟨u6a, 3, by decide, sd0, pu6a, r5_5, rfl, r20_5, fun _ => rfl⟩
    · have pu6a : u6a.pc = 0x4d94#64 := by simp [u6a, Result.toState, pcDig0B.res, RegFile.get, E.eval, CmpOp.eval, r5_5]
      have sa := step_addi c_4d94 rfl pu6a
      exact ⟨_, 4, le_rfl, sd0.trans sa, rfl, r5_5, rfl, r20_5, fun _ => rfl⟩
    · have pu6a : u6a.pc = 0x4d98#64 := by simp [u6a, Result.toState, pcDig0B.res, RegFile.get, E.eval, CmpOp.eval, r5_5]; decide
      exact ⟨u6a, 3, by decide, sd0, pu6a, r5_5, rfl, r20_5, fun _ => rfl⟩
  obtain ⟨u6, kd, hkd, sd0', pu6, r5_6, r12_6, r20_6, m6⟩ := midDig
  have sd1 := symRun_sound pcDig1B cd1 u6 pu6 (by simp [Result.obligs, pcDig1B.res, Oblig.all])
  let u7 := pcDig1B.res.toState u6
  have u7_10 : u7.getReg .x10 = w 0x1260 := rfl
  have u7_11 : u7.getReg .x11 = w (recordAt l n + 8) := by
    change u6.getReg .x20 + 8#64 = _; rw [r20_6]; exact bv_ofNat_add _ 8
  have u7_12 : u7.getReg .x12 = w (0x1260 + 8 * htL (l.val+1)) := by
    change u6.getReg .x12 + (w 0x1260) = _; rw [r12_6, w, w, bv_ofNat_add]; congr 1; omega
  have u7_5 : u7.getReg .x5 = w l.val := r5_6
  have u7_20 : u7.getReg .x20 = w (recordAt l n) := r20_6
  obtain ⟨u8, sm2, pu8, r8m, m8, cp8⟩ := move7_run (a := 0x1260) (n := htL (l.val+1))
    cm2 rfl pos u7_10 u7_11 u7_12 (by decide) (by omega) (.inl (by omega))
    (by unfold MEMORY_BYTES; omega) (by unfold MEMORY_BYTES; omega)
  have r5_8 : u8.getReg .x5 = w l.val := (r8m .x5 (by decide)).trans u7_5
  have r20_8 : u8.getReg .x20 = w (recordAt l n) := (r8m .x20 (by decide)).trans u7_20
  have se0 := symRun_sound pcExit0B ce0 u8 pu8 (by simp [Result.obligs, pcExit0B.res, Oblig.all])
  let u9a := pcExit0B.res.toState u8
  have finExit : ∃ t ke, ke ≤ 5 ∧ Steps im u8 ke ke t ∧ t.pc = Pre.hitExitPC l ∧
      t.getReg .x20 = w (recordAt l n) ∧ ∀ q, t.getMem q = u8.getMem q := by
    fin_cases l
    · have pu9a : u9a.pc = 0x4dc4#64 := by simp [u9a, Result.toState, pcExit0B.res, RegFile.get, E.eval, CmpOp.eval, r5_8]
      have se1 := symRun_sound pcExit1B ce1 u9a pu9a (by simp [Result.obligs, pcExit1B.res, Oblig.all])
      let u9b := pcExit1B.res.toState u9a
      have pu9b : u9b.pc = 0x4dcc#64 := by simp [u9b, Result.toState, pcExit1B.res, RegFile.get, E.eval, CmpOp.eval, show u9a.getReg .x5 = w 0 from r5_8]; decide
      have sj := step_jal (CodeAt.sub hc 65 1 (by decide)) rfl pu9b
      exact ⟨_, 5, le_rfl, (se0.trans se1).trans sj, rfl, r20_8, fun _ => rfl⟩
    · have pu9a : u9a.pc = 0x4dd0#64 := by simp [u9a, Result.toState, pcExit0B.res, RegFile.get, E.eval, CmpOp.eval, r5_8]
      have sj := step_jal (CodeAt.sub hc 66 1 (by decide)) rfl pu9a
      exact ⟨_, 3, by decide, se0.trans sj, rfl, r20_8, fun _ => rfl⟩
    · have pu9a : u9a.pc = 0x4dc4#64 := by simp [u9a, Result.toState, pcExit0B.res, RegFile.get, E.eval, CmpOp.eval, r5_8]; decide
      have se1 := symRun_sound pcExit1B ce1 u9a pu9a (by simp [Result.obligs, pcExit1B.res, Oblig.all])
      let u9b := pcExit1B.res.toState u9a
      have pu9b : u9b.pc = 0x4dd4#64 := by simp [u9b, Result.toState, pcExit1B.res, RegFile.get, E.eval, CmpOp.eval, show u9a.getReg .x5 = w 2 from r5_8]
      have sj := step_jal (CodeAt.sub hc 67 1 (by decide)) rfl pu9b
      exact ⟨_, 5, le_rfl, (se0.trans se1).trans sj, rfl, r20_8, fun _ => rfl⟩
  obtain ⟨t, ke, hke, sExit, pt, r20t, mt⟩ := finExit
  have last (d : Nat) (hd : d ≤ recordAt l n) : cell t d = cell u5 d := by
    refine (mt _).trans ((m8 _ ?_).trans (m6 _))
    rw [bv_ofNat_toNat_of_lt (by omega)]; simp; omega
  have mid (d : Nat) (hd : d < heap l n ∨ d = recordAt l n) : cell u5 d = cell u4 d := by
    apply m5; rw [bv_ofNat_toNat_of_lt (by omega)]; simp; omega
  have shape := (wots_cut (by omega) _).mp ok
  have tot := (((((((s1.trans s2).trans s2').trans s3).trans sm1).trans sd0').trans sd1).trans sm2).trans sExit
  have hpc2c : pc2B.res.cycles = 20 := rfl
  have hpc3c : pc3B.res.cycles = 9 := rfl
  have hcount : count l ≤ recordAt l n := by unfold count recordAt Retry.base SFit.retry; omega
  refine ⟨t, k1 + 17 + k3 + 9 + 5 * Release.words l + kd + 4 + 5 * htL (l.val+1) + ke,
    c1' + pc2B.res.cycles + c3' + pc3B.res.cycles + 5 * Release.words l + kd + 4 + 5 * htL (l.val+1) + ke,
    by unfold cost; omega, by unfold cost; omega,
    Steps.of_eq tot rfl rfl, pt, r20t, ?_,
    (last _ hcount).trans ((mid _ (.inl (by unfold count; omega))).trans u4_cnt),
    ⟨by unfold htTree; exact lt_of_le_of_lt (Nat.div_le_self _ _) (Short.pos_lt gd.pos),
     (last _ le_rfl).trans ((mid _ (.inr rfl)).trans u4_key),
     Release.pair (s := u5) (a := heap l n) (b := heap l n) (by omega) (fun k hk => last _ (by omega)) pair5,
     shape.1, fun k hk => ?_⟩⟩
  · intro q hq
    simp [frame] at hq
    refine (mt q).trans ((m8 q (by simp; omega)).trans ((m6 q).trans ((m5 q (by simp; omega)).trans (u4_mem q ?_ ?_))))
    all_goals rintro rfl; rw [show (w _).toNat = _ from bv_ofNat_toNat_of_lt (by unfold count recordAt Retry.base SFit.retry at *; omega)] at hq; omega
  · refine ⟨lt_of_lt_of_le (shape.2.1 k hk) (Nat.sub_le _ _), ?_⟩
    rw [show recordAt l n + 8*(1+k) = recordAt l n + 8 + 8*k by omega]
    refine (mt _).trans ((cp8 k hk).trans ?_)
    have countLo : 0x18040 ≤ count l ∧ count l < 0x18058 := by unfold count; omega
    refine (m6 _).trans ((m5 _ (by simp; rw [Nat.mod_eq_of_lt (by omega)]; omega)).trans
      ((u4_mem _ (Resume.distinct (by omega) (by omega) (by omega))
        (Resume.distinct (by omega) (by omega) (by omega))).trans ?_))
    have dig := digitsAt k hk
    unfold S2795.Machine.Img.ADDR_WOTS_DIGS at dig
    rw [bv_ofNat_add] at dig
    exact dig


def load : List (BitVec 32) := [0x0001a337,0x04033303]
def route (fail : Bool) := load ++ [if fail then 0x00830067#32 else 0x00030067#32]
def shared := FreshRows.reread ++ (route false ++ route true)

theorem shared_eq : shared = Starts.storeSharedWords := rfl
theorem shared_length : shared.length = 21 := rfl

shrincs_block loadBlock := symRun {} load 0x1000#64 2

def Aligned (dst : Word) :=
  (dst &&& ~~~1#64) = dst ∧ ((dst+8) &&& ~~~1#64) = dst+8

theorem route_run {entry dst : Word} (fail : Bool) (hc : CodeAt im entry (route fail))
    (hp : s.pc = entry) (tag : s.getMem 0x1a040 = dst) (al : Aligned dst) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = (if fail then dst+8 else dst) ∧
      ∀ q, t.getMem q = s.getMem q := by
  obtain ⟨head,go⟩ := split_code hc
  change CodeAt im (entry+8) _ at go
  have pre : ∃ t, Steps im s 2 2 t ∧ t.pc = entry+8 ∧ t.getReg .x6 = dst ∧
      ∀ q, t.getMem q = s.getMem q :=
    ⟨_,symRun_reloc loadBlock rfl head s hp (by simp only [Result.obligs,loadBlock.res,Oblig.all]),
      bv_reloc_pc0 entry 8,tag,fun _ => rfl⟩
  obtain ⟨v,st,pos,r,mem⟩ := pre
  let off := if fail then 8#12 else 0#12
  have fetch : fetch im v = some (.base (.JALR .x0 .x6 off)) :=
    (CodeAt.fetch_at go 0 _ rfl v (by simpa using pos)).trans (by cases fail <;> rfl)
  let toPC := if fail then dst+8 else dst
  have step : ordinaryStep v (.base (.JALR .x0 .x6 off)) = some (v.setPC toPC) := by
    cases fail
    · simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,off,
        toPC,r,signExtend12]
      exact congrArg v.setPC al.1
    · simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,off,
        toPC,r,signExtend12]
      exact congrArg v.setPC al.2
  exact ⟨_,st.trans (Steps.step fetch step (Steps.refl _)),rfl,mem⟩

variable {p : Parts} {sk : SecretKey} {msg : Message} {top : Scheme.Top}
    {x : BitVec 256} {fuel : Nat}

structure Linked (p : Parts) (l : Fin 3) : Prop where
  preStub : CodeAt p.image (Pre.preStubPC l) (Pre.preStub l)
  preCommon : CodeAt p.image 0x4b00#64 Pre.preCommon
  postStub : CodeAt p.image (postStubPC l) (postStub l)
  failHop : CodeAt p.image (failHopPC l) [failHop l]
  postCommon : CodeAt p.image 0x4cc8#64 postCommon
  read : CodeAt p.image 0x411c#64 FreshRows.reread
  yes : CodeAt p.image 0x4158#64 (route false)
  no : CodeAt p.image 0x4164#64 (route true)
  sharedInit : CodeAt p.image 0x5020 Winner.helpers
  winJump : ∃ d, decodeInstruction p.win = some (.base (.JAL .x0 d)) ∧ 0x26d0 + signExtend21 d = 0x411c#64
  failJump : ∃ d, decodeInstruction p.fail = some (.base (.JAL .x0 d)) ∧ 0x2338 + signExtend21 d = 0x4164#64
  startJump : ∃ d, decodeInstruction (p.exit l) = some (.base (.JAL .x0 d)) ∧
    Starts.pc (layer l) 8 + signExtend21 d = Pre.preStubPC l

theorem linked (sharedInit : CodeAt p.image 0x5020 Winner.helpers)
    (preStubAt : CodeAt p.image (Pre.preStubPC l) (Pre.preStub l))
    (preCommonAt : CodeAt p.image 0x4b00#64 Pre.preCommon)
    (postStubAt : CodeAt p.image (postStubPC l) (postStub l))
    (failHopAt : CodeAt p.image (failHopPC l) [failHop l])
    (postCommonAt : CodeAt p.image 0x4cc8#64 postCommon)
    (tail : CodeAt p.image 0x411c#64 shared)
    (win : ∃ d, decodeInstruction p.win = some (.base (.JAL .x0 d)) ∧ 0x26d0 + signExtend21 d = 0x411c#64)
    (fail : ∃ d, decodeInstruction p.fail = some (.base (.JAL .x0 d)) ∧ 0x2338 + signExtend21 d = 0x4164#64)
    (start : ∃ d, decodeInstruction (p.exit l) = some (.base (.JAL .x0 d)) ∧
      Starts.pc (layer l) 8 + signExtend21 d = Pre.preStubPC l) : Linked p l := by
  obtain ⟨read,r⟩ := split_code tail
  change CodeAt p.image 0x4158#64 _ at r
  obtain ⟨yes,no⟩ := split_code r
  change CodeAt p.image 0x4164#64 _ at no
  exact ⟨preStubAt,preCommonAt,postStubAt,failHopAt,postCommonAt,read,yes,no,sharedInit,win,fail,start⟩

theorem fail_at (fit : p.Fits) : CodeAt p.image 0x2338 [p.fail] := by
  have bound : 1816+p.tail.length < 2^32 := by
    have := fit.limit
    unfold MAX_PROGRAM_BYTES at this
    rw [p.length]; omega
  refine p.lift_at ?_ (by rfl)
  exact (Sr.UO.Retry.Lower.linked p.scan p.batch Starts.bootJump p.fail p.win p.hole1 p.hole2
    p.tail p.extra fit.space fit.h1 fit.h2 bound).2.2.2.2.2.2.2.1


open ShrincsGolfCandidate.S2795 (Node skSeedOf)

abbrev Answer := Option (Selected × Active × PrefixCache)

def choose (pos : HTPos) (l cr : Nat) (cache : PrefixCache) (r : TreeU) : Answer :=
  match r.top with
  | none => none
  | some (q,a) =>
    let win : Selected := ⟨q,(decodeHWotsTarget (l+1) cr a).getD []⟩
    some (win,r.active,insert cache l (htTree l pos.nat) win)

theorem miss_eq {pos : HTPos} (seed : BitVec 128) (up : Node)
    (miss : cache.wins.lookup (l.val,htTree l pos.nat) = none) :
    signTreeS (againU fullUP) seed pos l up cache =
      choose pos l (auth0Strip (l.val+1) up).2 cache <$>
        htTreeU (againU fullUP) seed l (htTree l pos.nat) (pos.leafAt l)
          (htTree (l.val+1) pos.nat) (pos.leafAt (l.val+1)) (auth0Strip (l.val+1) up).2 := by
  simp only [signTreeS,miss,map_eq_bind_pure_comp]
  refine bind_congr fun t => ?_
  simp only [Function.comp,choose]
  rcases t.top with _ | ⟨q,a⟩ <;> rfl

def effects (l : Fin 3) (cache : PrefixCache) :=
  FreshRows.workFrame l ++ [(0x3c000,0x3c210)] ++ frame l (wins l cache.wins).length

def result (l : Fin 3) (gd : GoodDigest) (j : Nat) (cache : PrefixCache)
    (t : MachineState) : Answer → Prop
  | none => t.pc = missExitPC l ∧ Resume.Pending t j cache
  | some (win,active,next) =>
    t.pc = Pre.hitExitPC l ∧ Resume.Pending t j next ∧ (∀ k < l.val, (wins k next.wins).length ≤ j) ∧
    (∃ i < 26, t.getReg .x20 = w (recordAt l i) ∧ WinAt t l i (htTree l gd.pos.nat) win) ∧
    Fold91.Trace.Recorded (layer l) (gd.pos.leafAt l) active t

def budget (l : Fin 3) := FreshRows.treeBudget l + 16 + writeCap l

structure Finished (p : Parts) (l : Fin 3) (gd : GoodDigest) (sk : SecretKey)
    (msg : Message) (top : Scheme.Top) (x : BitVec 256) (fuel i j : Nat) (cache : PrefixCache)
    (s t : MachineState) (y : Answer) (c : ExecCost) : Prop where
  cycles : c.cycles ≤ Sr.UO.Retry.Lower.SFit2.fresh l + Sr.UO.Retry.Lower.price (layer l)
  frame : MemEqOutside (effects l cache) s t
  checkpoint : Resume.Saved p t sk msg top x fuel i j gd.pos
  digest : DigMem t gd
  out : result l gd j cache t y

theorem work_keep (fit : p.Fits) (mem : MemEqOutside (FreshRows.workFrame l) s t)
    (sv : Resume.Saved p s sk msg top x fuel i j gd.pos) (a : Ready s j l cache) :
    Resume.Saved p t sk msg top x fuel i j gd.pos ∧ Ready t j l cache := by
  obtain ⟨keep,pref⟩ := FreshRows.tree_keep (gd := gd) fit mem sv a.1.prefixAt
  exact ⟨keep,⟨pref,a.1.one,a.1.zero⟩,a.2⟩

theorem postStub_aligned (l : Fin 3) : Aligned (postStubPC l) := by
  unfold Aligned postStubPC; fin_cases l <;> decide

theorem failure (fit : p.Fits) (hc : Linked p l) (hp : s.pc = 0x2338)
    (tag : s.getMem 0x1a040 = postStubPC l) :
    ∃ t, Steps p.image s 5 5 t ∧ t.pc = missExitPC l ∧ ∀ q, t.getMem q = s.getMem q := by
  obtain ⟨d,dec,dst⟩ := hc.failJump
  have jump := Sr.UO.Retry.jump (fail_at fit) d dec hp
  rw [dst] at jump
  obtain ⟨v,st,pos,mem⟩ := route_run (s := s.setPC 0x4164#64) true hc.no rfl tag (postStub_aligned l)
  have hop := Sr.UO.Retry.jump hc.failHop (![0x8, 0x2e0, 0x8] l) (by fin_cases l <;> rfl) pos
  have eq : failHopPC l + signExtend21 (![0x8, 0x2e0, 0x8] l) = missExitPC l := by fin_cases l <;> rfl
  rw [eq] at hop
  exact ⟨_,(jump.trans st).trans hop,rfl,mem⟩

theorem yes_run (hc : Linked p l)
    (hp : s.pc = 0x4158#64) (tag : s.getMem 0x1a040 = postStubPC l)
    (dg : DigMem s gd) (hn : n < 26) (size : cell s (count l) = w n)
    (a : PairAt s 0x60000 (htShape l) win.pair) (ok : WotsOK (l.val+1) win.word)
    (digitsAt : WDigs s win.word (htL (l.val+1))) :
    ∃ t k cyc, k ≤ writeCap l ∧ cyc ≤ writeCap l ∧ Steps p.image s k cyc t ∧
      t.pc = Pre.hitExitPC l ∧ t.getReg .x20 = w (recordAt l n) ∧ MemEqOutside (frame l n) s t ∧
      cell t (count l) = w (n+1) ∧ WinAt t l n (htTree l gd.pos.nat) win := by
  obtain ⟨v,st,pos,m⟩ := route_run false hc.yes hp tag (postStub_aligned l)
  obtain ⟨u,su,pu,r10,mu⟩ := postStub_run hc.postStub pos
  have mu' : ∀ q, u.getMem q = s.getMem q := fun q => (mu q).trans (m q)
  have pair : PairAt u 0x60000 (htShape l) win.pair :=
    Release.pair (a := 0x60000) (b := 0x60000) (by omega) (fun _ _ => mu' _) a
  obtain ⟨t,kp,cycp,hkp,hcycp,last,endAt,addr,mem,num,h⟩ := postCommon_run hc.postCommon pu r10
    (Winner.digest_keep dg (fun q _ _ => mu' q)) hn ((mu' _).trans size) pair ok
    (fun k hk => (mu' _).trans (digitsAt k hk))
  have bd : 3 + 2 + (cost l + 25) ≤ writeCap l := by fin_cases l <;> decide
  exact ⟨t, 3+2+kp, 3+2+cycp, by omega, by omega, (st.trans su).trans last, endAt, addr,
    fun q hq => (mem q hq).trans (mu' q), num, h⟩

theorem stage_cost (l : Fin 3) :
    3 + 2 + cost l + 25 ≤ writeCap l ∧ writeCap l ≤ 104393 ∧
    Sr.UO.Retry.Lower.SFit2.hit l ≤ Sr.UO.Retry.Lower.SFit2.fresh l := by
  fin_cases l <;> decide

theorem tag_keep (mem : MemEqOutside (FreshRows.workFrame l) s t) :
    t.getMem 0x1a040 = s.getMem 0x1a040 := by
  have ne : l.val ≠ 3 := by omega
  have := FreshRows.slab_room l
  apply mem
  simp [FreshRows.workFrame,SFit.treeFrame,ne,FreshRows.searchFrame]
  omega

theorem after_write {active : Active} (fit : p.Fits) (hn : n < 26)
    (mem : MemEqOutside (frame l n) s t)
    (sv : Resume.Saved p s sk msg top x fuel i j gd.pos) (dg : DigMem s gd)
    (saved : Fold91.Trace.Recorded (layer l) (gd.pos.leafAt l) active s) :
    Resume.Saved p t sk msg top x fuel i j gd.pos ∧ DigMem t gd ∧
      Fold91.Trace.Recorded (layer l) (gd.pos.leafAt l) active t := by
  obtain ⟨lo,sep,hi,_⟩ := bounds l hn
  have := FreshRows.slab_room l
  refine ⟨sv.keep fit ?_,Winner.digest_keep dg ?_,FreshRows.recorded_keep ?_ saved⟩
  all_goals try unfold Resume.Preserve
  all_goals intros; apply mem; simp [frame,count]; omega


theorem fresh_finish {cr : Nat} {y : TreeU} {c : ExecCost}
    (fit : p.Fits) (hc : Linked p l) (cap : j ≤ REJ_CAP)
    (tag : s.getMem 0x1a040 = postStubPC l) (sv : Resume.Saved p s sk msg top x fuel i j gd.pos)
    (a : Ready s j l cache) (q : FreshRows.Queried l gd cr 0x4158#64 s t y c)
    (ok : ∀ pair ans, y.top = some (pair,ans) →
      WotsOK (l.val+1) ((decodeHWotsTarget (l.val+1) cr ans).getD [])) :
    ∃ k cyc u, k ≤ writeCap l ∧ Steps p.image t k cyc u ∧
      Finished p l gd sk msg top x fuel i j cache s u (choose gd.pos l cr cache y)
        (c.add ⟨k,cyc,0,0⟩) := by
  obtain ⟨checkpoint,r⟩ := work_keep (gd := gd) fit q.frame sv a
  have ptr := (tag_keep q.frame).trans tag
  have out := q.out
  have costBound := q.cycles
  have capBd := (stage_cost l).2.1
  unfold choose
  cases eq : y.top with
  | none =>
    rw [eq] at out
    obtain ⟨u,st,pos,mem⟩ := failure fit hc out.1 ptr
    have old := r.1
    refine ⟨5,5,_,by fin_cases l <;> decide,st,?_,?_,checkpoint.keep fit (fun q _ => mem q),
      Winner.digest_keep q.digest (fun q _ _ => mem q),pos,
      old.prefixAt.keep (fun _ _ => mem _),old.one,old.zero⟩
    · simp only [ExecCost.add]; omega
    · intro d hd
      simp only [effects,List.forall_mem_append] at hd
      exact (mem d).trans (q.frame d hd.1.1)
  | some z =>
    rcases z with ⟨pair,ans⟩
    rw [eq] at out
    obtain ⟨pos,atPair,digs⟩ := out
    let win : Selected := ⟨pair,(decodeHWotsTarget (l.val+1) cr ans).getD []⟩
    let n := (wins l cache.wins).length
    have hn : n < 26 := by
      have bound : n ≤ j := r.2 _ le_rfl
      change j ≤ 25 at cap
      omega
    obtain ⟨u,k,cyc,hk,hcyc,st,pu,addr,mem,num,h⟩ := yes_run (win := win) hc pos ptr q.digest hn
      (r.1.prefixAt.win l l.isLt).2.1 atPair (ok pair ans eq) digs
    obtain ⟨next,lower⟩ := commit r cap rfl mem num h
    obtain ⟨sv',dg',act'⟩ := after_write fit hn mem checkpoint q.digest q.saved
    refine ⟨k,cyc,u,hk,st,?_,?_,sv',dg',pu,next,lower,⟨n,hn,addr,h⟩,act'⟩
    · simp only [ExecCost.add]; omega
    · intro d hd
      simp only [effects,List.forall_mem_append] at hd
      exact (mem d hd.2).trans (q.frame d hd.1.1)

theorem cached_finish {y : Answer} {c : ExecCost}
    (fit : p.Fits) (sv : Resume.Saved p s sk msg top x fuel i j gd.pos)
    (dg : DigMem s gd) (a : Ready s j l cache)
    (q : Pre.PreHit s t l (htTree l gd.pos.nat) (gd.pos.leafAt l) win cache y c) :
    Finished p l gd sk msg top x fuel i j cache s t y c := by
  obtain ⟨pos,⟨_,cy,mem⟩,⟨k,hk,ptr,winner⟩,⟨act,rfl,active⟩,_⟩ := q
  have ne : l.val ≠ 3 := by omega
  have := FreshRows.slab_room l
  have keep : MemEqOutside (SFit.treeFrame l true) s t := mem
  have pref := a.1.prefixAt.keep (t := t) (by
    intro d hd
    apply keep
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp [SFit.treeFrame,ne]; omega)
  have hkeep : ∀ a : Word, 0xb80000 ≤ a.toNat → a.toNat < 0xeda000 → t.getMem a = s.getMem a := by
    intro d lo hi
    apply keep
    simp [SFit.treeFrame,ne]; omega
  have hrec : ∀ d ≤ 22, cell t (recordAt l k + 8 * d) = cell s (recordAt l k + 8 * d) := by
    intro d hd
    obtain ⟨_,sep,lim,_⟩ := bounds l hk
    apply hkeep _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have hheap : ∀ d < Release.words l, cell t (heap l k + 8 * d) = cell s (heap l k + 8 * d) := by
    intro d hd
    obtain ⟨lo,sep,_,_⟩ := bounds l hk
    apply hkeep _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  refine ⟨?_,?_,sv.keep fit ?_,Winner.digest_keep dg ?_,pos,
    ⟨pref,a.1.one,a.1.zero⟩,fun d hd => a.2 d (by omega),⟨k,hk,ptr,?_⟩,active⟩
  · have := (stage_cost l).2.2
    change c.cycles ≤ Sr.UO.Retry.Lower.SFit2.hit l at cy
    omega
  · intro d hd
    apply keep
    simp only [effects,FreshRows.workFrame,List.forall_mem_append] at hd
    have inc : SFit.treeFrame l true = SFit.treeFrame l false ++ [(0x3c000,0x3c210)] := by
      simp [SFit.treeFrame]
    rw [inc,List.forall_mem_append]
    exact ⟨hd.1.1.1,hd.1.2⟩
  · intro d hd
    apply keep
    simp [SFit.treeFrame,ne]; omega
  · intro d lo hi
    apply keep
    simp [SFit.treeFrame,ne]; omega
  · have maxL : htL (l.val+1) ≤ 22 := by fin_cases l <;> decide
    exact ⟨winner.bound,(hrec 0 (by decide)).trans winner.key,
      Release.pair (a := heap l k) (b := heap l k) (s := s) (by omega) hheap winner.pair,
      winner.size,fun j hj => ⟨(winner.digit j hj).1,(hrec (1+j) (by omega)).trans (winner.digit j hj).2⟩⟩

theorem signTree_run (fit : p.Fits) (hc : Linked p l) (cap : j ≤ REJ_CAP)
    (hp : s.pc = Starts.pc (layer l)) (base : s.getReg .x3 = w (dataBase p.runtime))
    (tr : s.getReg .x18 = w (htTree l gd.pos.nat)) (tag : s.getMem 0x1a040 = postStubPC l)
    (sv : Resume.Saved p s sk msg top x fuel i j gd.pos) (dg : DigMem s gd)
    (a : Ready s j l cache) (up : Node)
    (carry : s.getMem 0x1a038 = w (auth0Strip (l.val+1) up).2) :
    SimRun p.image s (signTreeS (againU fullUP) (skSeedOf sk) gd.pos l up cache)
      (budget l) (Finished p l gd sk msg top x fuel i j cache s) := by
  obtain ⟨d,dec,dst⟩ := hc.startJump
  cases hit : cache.wins.lookup (l.val,htTree l gd.pos.nat) with
  | some win =>
    have call := Pre.hit_run (up := up) fit hc.sharedInit hc.preStub hc.preCommon d dec dst hp sv.inp base tr dg a.1.prefixAt hit
    refine call.conseq ?_ (fun t y c q _ => cached_finish fit sv dg a q)
    have := (stage_cost l).2.2
    unfold budget FreshRows.treeBudget; omega
  | none =>
    obtain ⟨off,jump,target⟩ := hc.winJump
    have lt : 0 < htCarryT (l.val+1) := by fin_cases l <;> decide
    have call := Pre.again_run fit hc.sharedInit hc.preStub hc.preCommon hc.read off jump target d dec dst hp sv.inp
      base tr dg a.1.prefixAt hit carry (Nat.mod_lt _ lt)
    rw [miss_eq (l := l) _ _ hit]
    refine SimRun.then_steps_var ((call.inv (valid _ _ _ _ _ _ _ l.isLt)).map _) ?_
    rintro t _ c ⟨y,⟨q,ok⟩,rfl⟩ _
    exact fresh_finish fit hc cap tag sv a q ok

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Store
