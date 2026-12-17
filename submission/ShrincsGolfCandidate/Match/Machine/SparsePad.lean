-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.SparseCycle
import ShrincsGolfCandidate.Match.BudCode

/-! # Append a fresh winner to the retry heaps
Each layer has its own count. Earlier successes in the same attempt may
already occupy other layers of the destination page. -/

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

/-- Reload the key and count from the same addresses as the lookup.
x20 remains the record pointer through both dword copies. -/
def pointers (l : Fin 3) : List (BitVec 32) :=
  [0x027f0333,0x01f30a33,![0x00b805b7,0x00b885b7,0x00b985b7] l,
   0x006585b3,0x00060537,![0x00068637,0x00070637,0x00068637] l,
   0x00018237,![0x04020213,0x04820213,0x05020213] l,0x001f0f13]
def publish : List (BitVec 32) := [0x012a3023,0x01e23023]
def digits (l : Fin 3) : List (BitVec 32) :=
  [0x00001537,0x26050513,0x008a0593,![0x0b050613,0x0a850613,0x0b050613] l]
def moveSub : List (BitVec 32) := Release.moveCode ++ [0x00008067#32]
def MoveAt (im : Image) : Prop := CodeAt im 0x510c moveSub
theorem moveSub_length : moveSub.length = 6 := rfl

private theorem moveSub_run {im : Image} {pc : Word} {call : BitVec 32} {e : BitVec 21}
    {a b n : Nat} (hm : MoveAt im) (hc : CodeAt im pc [call])
    (dec : decodeInstruction call = some (.base (.JAL .x1 e)))
    (target : pc + signExtend21 e = 0x510c) (hp : s.pc = pc) (len : 0 < n)
    (x : s.getReg .x10 = w a) (y : s.getReg .x11 = w b)
    (z : s.getReg .x12 = w (a+8*n)) (aa : a%8 = 0) (ba : b%8 = 0)
    (sep : a+8*n ≤ b ∨ b+8*n ≤ a) (lo : a+8*n ≤ MEMORY_BYTES) (hi : b+8*n ≤ MEMORY_BYTES) :
    ∃ t, Steps im s (5*n+2) (5*n+2) t ∧ t.pc = pc+4 ∧
      RegsPreserved Release.cl (s.setReg .x1 (pc+4)) t ∧ MemEqOutside [(b,b+8*n)] s t ∧
      Release.Copied s t a b n := by
  have hf := (CodeAt.fetch_at hc 0 call rfl s (by simpa using hp)).trans dec
  let s1 := (s.setReg .x1 (pc+4)).setPC (pc + signExtend21 e)
  have s0 : Steps im s 1 1 s1 := Steps.step hf (by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,hp,s1]) (Steps.refl _)
  obtain ⟨mc,ret⟩ := split_code hm
  rw [Fold91.next,show Release.moveCode.length = 5 from rfl] at ret
  obtain ⟨u,su,pos,regs,mem,cp⟩ :=
    Release.move_run mc (s := s1) target len x y z aa ba sep lo hi
  have hu_x1 : u.getReg .x1 = pc + 4 := (regs .x1 (by decide)).trans rfl
  have hf_ret := (CodeAt.fetch_at ret 0 0x00008067#32 rfl u (by simpa [BitVec.add_assoc] using pos)).trans
    (show decodeInstruction 0x00008067#32 = some (.base (.JALR .x0 .x1 0)) from rfl)
  let t := u.setPC (u.getReg .x1 &&& ~~~1#64)
  have s2 : Steps im u 1 1 t := Steps.step hf_ret (by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,signExtend12,MachineState.setReg,t])
    (Steps.refl _)
  have ht_pc : t.pc = pc + 4 := by
    change u.getReg .x1 &&& ~~~1#64 = pc + 4
    rw [hu_x1]
    apply bv_and_not_one_of_even
    have := hc.2.1
    rw [BitVec.toNat_add]
    change (pc.toNat+4)%2^64%2 = 0
    omega
  refine ⟨t,Steps.of_eq ((s0.trans su).trans s2) (by omega) (by omega),ht_pc,
    fun r hr => regs r hr,mem,cp⟩

private theorem saveSub_retry {im : Image} {pc : Word} {call : BitVec 32} {e : BitVec 21}
    {i : Nat} {q : VT × VT} (hm : MoveAt im) (hc : CodeAt im pc [call])
    (dec : decodeInstruction call = some (.base (.JAL .x1 e)))
    (target : pc + signExtend21 e = 0x510c) (hi : i ≤ REJ_CAP) (hl : l.val < 3)
    (hp : s.pc = pc) (src : s.getReg .x10 = 0x60000)
    (dst : s.getReg .x11 = w (Retry.heap l i))
    (stop : s.getReg .x12 = w (0x60000+8*Release.words l))
    (h : PairAt s 0x60000 (htShape l) q) :
    ∃ t, Steps im s (5*Release.words l+2) (5*Release.words l+2) t ∧ t.pc = pc+4 ∧
      RegsPreserved Release.cl (s.setReg .x1 (pc+4)) t ∧
      MemEqOutside [(Retry.heap l i,Retry.heap l i+8*Release.words l)] s t ∧
      PairAt t (w (Retry.heap l i)) (htShape l) q := by
  obtain ⟨low,al,_⟩ := Release.retry_room (l := l.val) hi hl
  have bound : 0 < Release.words l ∧ Release.words l ≤ 8192 := by fin_cases l <;> decide
  have up : Retry.heap l i + 8*Release.words l ≤ MEMORY_BYTES := by
    change i ≤ 25 at hi
    unfold Retry.heap Retry.base SFit.retry MEMORY_BYTES
    split_ifs <;> omega
  obtain ⟨t,run,pos,regs,fr,cp⟩ := moveSub_run (a := 0x60000) hm hc dec target hp bound.1
    src dst stop (by decide) al (Or.inl (by omega)) (by unfold MEMORY_BYTES; omega) up
  exact ⟨_,run,pos,regs,fr,Release.pair (by omega) cp h⟩

def code (l : Fin 3) (m1 m2 : BitVec 32) := (Winner.head l ++ (pointers l ++ publish)) ++
    ([m1] ++ (digits l ++ [m2]))

theorem length (l : Fin 3) (m1 m2 : BitVec 32) : (code l m1 m2).length = 26 := rfl
shrincs_block ptr0 := symRun {} (pointers 0) 0x1000#64 9
shrincs_block ptr1 := symRun {} (pointers 1) 0x1000#64 9
shrincs_block ptr2 := symRun {} (pointers 2) 0x1000#64 9
shrincs_block pub := symRun {} publish 0x1000#64 2
shrincs_block dig0 := symRun {} (digits 0) 0x1000#64 4
shrincs_block dig1 := symRun {} (digits 1) 0x1000#64 4

structure Args (l : Fin 3) (n tree : Nat) (s : MachineState) : Prop where
  src : s.getReg .x10 = 0x60000
  dst : s.getReg .x11 = w (heap l n)
  stop : s.getReg .x12 = w (0x60000+8*Release.words l)
  addr : s.getReg .x20 = w (recordAt l n)
  key : s.getReg .x18 = w tree
  num : s.getReg .x4 = w (count l)
  size : s.getReg .x30 = w (n+1)

theorem pointers_run (hc : CodeAt im pc (pointers l)) (hp : s.pc = pc)
    (key : s.getReg .x18 = w tree) (len : s.getReg .x30 = w n)
    (ptr : s.getReg .x31 = w (recordAt l 0)) (stride : s.getReg .x7 = w 0x21000) :
    ∃ t, Steps im s 9 12 t ∧ t.pc = pc+36 ∧ Args l n tree t ∧ ∀ q, t.getMem q = s.getMem q := by
  have addr : s.getReg .x30 * s.getReg .x7 + s.getReg .x31 = w (recordAt l n) := by
    rw [len,stride,ptr,w,w,w,w,bv_ofNat_mul,bv_ofNat_add]
    congr 1
    unfold recordAt base SFit.retry; omega
  have dest : s.getReg .x30 * s.getReg .x7 + w (heap l 0) = w (heap l n) := by
    rw [len,stride,w,w,w,w,bv_ofNat_mul,bv_ofNat_add]
    congr 1
    unfold heap base SFit.retry; omega
  have num : s.getReg .x30 + 1#64 = w (n+1) := by rw [len]; exact bv_ofNat_add n 1
  fin_cases l
  · exact ⟨_,symRun_reloc ptr0 rfl hc s hp trivial,bv_reloc_pc0 pc 36,
      ⟨rfl,dest,rfl,addr,key,rfl,num⟩,fun _ => rfl⟩
  · exact ⟨_,symRun_reloc ptr1 rfl hc s hp trivial,bv_reloc_pc0 pc 36,
      ⟨rfl,dest,rfl,addr,key,rfl,num⟩,fun _ => rfl⟩
  · exact ⟨_,symRun_reloc ptr2 rfl hc s hp trivial,bv_reloc_pc0 pc 36,
      ⟨rfl,dest,rfl,addr,key,rfl,num⟩,fun _ => rfl⟩

theorem digits_run (hc : CodeAt im pc (digits l)) (hp : s.pc = pc)
    (addr : s.getReg .x20 = w (recordAt l n)) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = pc+16 ∧ t.getReg .x10 = 0x1260 ∧
      t.getReg .x11 = w (recordAt l n+8) ∧ t.getReg .x12 = w (0x1260+8*htL (l.val+1)) ∧
      t.getReg .x20 = w (recordAt l n) ∧ ∀ q, t.getMem q = s.getMem q := by
  have dst : s.getReg .x20 + 8#64 = w (recordAt l n+8) := by rw [addr]; exact bv_ofNat_add _ 8
  fin_cases l
  · exact ⟨_,symRun_reloc dig0 rfl hc s hp trivial,bv_reloc_pc0 pc 16,rfl,dst,rfl,addr,fun _ => rfl⟩
  · exact ⟨_,symRun_reloc dig1 rfl hc s hp trivial,bv_reloc_pc0 pc 16,rfl,dst,rfl,addr,fun _ => rfl⟩
  · exact ⟨_,symRun_reloc dig0 rfl hc s hp trivial,bv_reloc_pc0 pc 16,rfl,dst,rfl,addr,fun _ => rfl⟩

theorem publish_run (hc : CodeAt im pc publish) (hp : s.pc = pc)
    (hi : n < 26) (a : Args l n tree s) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = pc+8 ∧ Args l n tree t ∧
      cell t (count l) = w (n+1) ∧ cell t (recordAt l n) = w tree ∧
      ∀ q, q ≠ w (count l) → q ≠ w (recordAt l n) → t.getMem q = s.getMem q := by
  have ne : w (recordAt l n) ≠ w (count l) := by
    unfold recordAt base SFit.retry count
    exact Resume.distinct (by omega) (by omega) (by omega)
  refine ⟨_,symRun_reloc pub rfl hc s hp ?_,bv_reloc_pc0 pc 8,⟨a.src,a.dst,a.stop,a.addr,a.key,a.num,a.size⟩,?_,?_,?_⟩
  · simp only [Result.obligs,pub.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,a.addr,a.num,
      BitVec.add_zero]
    unfold count recordAt base SFit.retry
    constructor <;> apply accessValid_of_align8 <;> (try unfold MEMORY_BYTES) <;> omega
  · simp [cell,SymState.toState_getMem,pub.res,memEval,Addr.eval,E.eval,a.num,a.size,w]
  · simp [cell,SymState.toState_getMem,pub.res,memEval,Addr.eval,E.eval,a.num,a.addr,a.key,
      w,show BitVec.ofNat 64 (recordAt l n) ≠ BitVec.ofNat 64 (count l) from ne]
  · intro q h g
    simp [SymState.toState_getMem,pub.res,memEval,Addr.eval,E.eval,a.num,a.addr,h,g]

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

theorem setup_run (hc : CodeAt im pc (Winner.head l ++ (pointers l ++ publish)))
    (hp : s.pc = pc) (dg : DigMem s gd) (hn : n < 26) (size : cell s (count l) = w n) :
    ∃ t, Steps im s 20 23 t ∧ t.pc = pc+80 ∧ Args l n (htTree l gd.pos.nat) t ∧
      cell t (count l) = w (n+1) ∧ cell t (recordAt l n) = w (htTree l gd.pos.nat) ∧
      ∀ q, q ≠ w (count l) → q ≠ w (recordAt l n) → t.getMem q = s.getMem q := by
  obtain ⟨head,r⟩ := split_code hc
  change CodeAt im (pc+36) _ at r
  obtain ⟨ptr,post⟩ := split_code r
  obtain ⟨u,st,pu,_,mem,key,_,num,addr,stride⟩ := Winner.head_run head hp dg
  obtain ⟨v,uv,pv,av,mv⟩ := pointers_run ptr pu key (num.trans size) addr stride
  obtain ⟨t,vt,pt,a,c,k,mt⟩ := publish_run post pv hn av
  change t.pc = pc+36+36+8 at pt
  rw [BitVec.add_assoc,BitVec.add_assoc] at pt
  exact ⟨_,(st.trans uv).trans vt,pt,a,c,k,fun q h g => (mt q h g).trans ((mv q).trans (mem q))⟩


def insert (cache : PrefixCache) (l tree : Nat) (win : Selected) : PrefixCache :=
  {cache with wins := ((l,tree),win) :: cache.wins}

/-- Old records below the new index, and every record of either other
layer, remain readable even if their attempt numbers coincide. -/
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


def cost (l : Nat) := 20 + (5*Release.words l+2) + 4 + (5*htL (l+1)+2)

/-- The only writes are the count, the selected heap and the selected
record. The loop lengths include all padding in the binary heap. -/
theorem write_run (hm : MoveAt im) {m1 m2 : BitVec 32} {e1 e2 : BitVec 21}
    (hc : CodeAt im pc (code l m1 m2))
    (dec1 : decodeInstruction m1 = some (.base (.JAL .x1 e1)))
    (t1 : pc + 80 + signExtend21 e1 = 0x510c)
    (dec2 : decodeInstruction m2 = some (.base (.JAL .x1 e2)))
    (t2 : pc + 100 + signExtend21 e2 = 0x510c) (hp : s.pc = pc)
    (dg : DigMem s gd) (hn : n < 26) (size : cell s (count l) = w n)
    (a : PairAt s 0x60000 (htShape l) win.pair) (ok : WotsOK (l.val+1) win.word)
    (digitsAt : WDigs s win.word (htL (l.val+1))) :
    ∃ t, Steps im s (cost l) (cost l+3) t ∧ t.pc = pc+104 ∧
      t.getReg .x20 = w (recordAt l n) ∧ MemEqOutside (frame l n) s t ∧
      cell t (count l) = w (n+1) ∧ WinAt t l n (htTree l gd.pos.nat) win := by
  obtain ⟨head,r⟩ := split_code hc
  change CodeAt im (pc+80) _ at r
  obtain ⟨move,r⟩ := split_code r
  change CodeAt im (pc+80+4) _ at r
  rw [BitVec.add_assoc] at r
  obtain ⟨args,copy⟩ := split_code r
  change CodeAt im (pc+84+16) _ at copy
  rw [BitVec.add_assoc pc 84 16] at copy
  obtain ⟨u,su,pu,reg,num,key,mem⟩ := setup_run head hp dg hn size
  obtain ⟨lo,sep,hi,al,pos,max⟩ := bounds l hn
  have countLo : 0x18040 ≤ count l ∧ count l < 0x18058 := by unfold count; omega
  have keep (d : Nat) (hd : d < 0x10000 ∨ 0x60000 ≤ d ∧ d < 0x70000) :
      cell u d = cell s d := mem _ (Resume.distinct (by omega) (by omega) (by omega))
        (Resume.distinct (by omega) (by omega) (by omega))
  have orig : PairAt u 0x60000 (htShape l) win.pair := by
    refine Release.pair (a := 0x60000) (b := 0x60000) (by omega) ?_ a
    have cap : Release.words l ≤ 8192 := by fin_cases l <;> decide
    exact fun k hk => keep _ (by omega)
  obtain ⟨v,uv,pv,rv,mv,pair⟩ :=
    saveSub_retry hm move dec1 t1 (i := n) (by change n ≤ 25; omega) l.isLt pu reg.src reg.dst reg.stop orig
  have rv20 : v.getReg .x20 = w (recordAt l n) :=
    (rv .x20 (by decide)).trans reg.addr
  have pv' : v.pc = pc + 84 := pv.trans (BitVec.add_assoc pc 80 4)
  obtain ⟨z,vz,pz,src,dst,stop,addr,mz⟩ := digits_run args pv' rv20
  have pz' : z.pc = pc + 100 := pz.trans (BitVec.add_assoc pc 84 16)
  obtain ⟨t,zt,pt,rt,mt,cp⟩ := moveSub_run (a := 0x1260) (n := htL (l.val+1))
    hm copy dec2 t2 pz' pos src dst stop (by decide) (by omega) (.inl (by omega))
    (by unfold MEMORY_BYTES; omega) (by unfold MEMORY_BYTES; omega)
  have pt' : t.pc = pc + 104 := pt.trans (BitVec.add_assoc pc 100 4)
  have last (d : Nat) (hd : d ≤ recordAt l n) : cell t d = cell v d := by
    refine (mt _ ?_).trans (mz _)
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp; omega
  have mid (d : Nat) (hd : d < heap l n ∨ d = recordAt l n) : cell v d = cell u d := by
    apply mv
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp; omega
  have shape := (wots_cut (by omega) _).mp ok
  have bill : 23+(5*Release.words l+2)+4+(5*htL (l.val+1)+2) = cost l+3 := by unfold cost; omega
  have steps := ((su.trans uv).trans vz).trans zt
  rw [bill] at steps
  refine ⟨_,steps,pt',(rt _ (by decide)).trans addr,?_,
    (last _ (by omega)).trans ((mid _ (by omega)).trans num),⟨?_,
      (last _ le_rfl).trans ((mid _ (.inr rfl)).trans key),?_,shape.1,?_⟩⟩
  · intro q hq
    simp [frame] at hq
    refine (mt q (by simp; omega)).trans ((mz q).trans ((mv q (by simp; omega)).trans
      (mem q ?_ ?_)))
    all_goals rintro rfl; rw [show (w _).toNat = _ from bv_ofNat_toNat_of_lt (by omega)] at hq; omega
  · exact lt_of_le_of_lt (Nat.div_le_self _ _) (Short.pos_lt gd.pos)
  · refine Release.pair (s := v) (a := heap l n) (b := heap l n) (by omega) ?_ pair
    exact fun k hk => last _ (by omega)
  · intro k hk
    refine ⟨lt_of_lt_of_le (shape.2.1 k hk) (Nat.sub_le _ _),?_⟩
    rw [show recordAt l n + 8*(1+k) = recordAt l n+8+8*k by omega,cp k hk]
    refine (mz _).trans ((mid _ (by omega)).trans ((keep _ (by omega)).trans ?_))
    have dig := digitsAt k hk
    unfold S2795.Machine.Img.ADDR_WOTS_DIGS at dig
    rw [bv_ofNat_add] at dig
    exact dig


/-- The caller spills the address of this layer's insertion block at
0x1a040. The two returns share the pointer. On failure skip the entire
insertion block and the success jump. -/
def load : List (BitVec 32) := [0x0001a337,0x04033303]
def route (fail : Bool) := load ++ [if fail then 0x06c30067#32 else 0x00030067]
def shared := FreshRows.reread ++ (route false ++ route true)
def stage (l : Fin 3) (prepA prepR m1 m2 : BitVec 32) :=
  FreshRows.driver l 0x0d80006f#32 prepA prepR ++ code l m1 m2

theorem lengths (l : Fin 3) (prepA prepR m1 m2 : BitVec 32) :
    (stage l prepA prepR m1 m2).length = 73 ∧ shared.length = 21 := by
  rw [stage,List.length_append,FreshRows.driver_length,length]
  exact ⟨rfl,rfl⟩

shrincs_block loadBlock := symRun {} load 0x1000#64 2

def Aligned (pc : Word) :=
  ((pc+188) &&& ~~~1#64) = pc+188 ∧ ((pc+296) &&& ~~~1#64) = pc+296

theorem route_run {entry : Word} (fail : Bool) (hc : CodeAt im entry (route fail))
    (hp : s.pc = entry) (tag : s.getMem 0x1a040 = pc+188) (al : Aligned pc) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = (if fail then pc+296 else pc+188) ∧
      ∀ q, t.getMem q = s.getMem q := by
  obtain ⟨head,go⟩ := split_code hc
  change CodeAt im (entry+8) _ at go
  have pre : ∃ t, Steps im s 2 2 t ∧ t.pc = entry+8 ∧ t.getReg .x6 = pc+188 ∧
      ∀ q, t.getMem q = s.getMem q :=
    ⟨_,symRun_reloc loadBlock rfl head s hp (by simp only [Result.obligs,loadBlock.res,Oblig.all]),
      bv_reloc_pc0 entry 8,tag,fun _ => rfl⟩
  obtain ⟨v,st,pos,r,mem⟩ := pre
  let off := if fail then 108#12 else 0#12
  have fetch : fetch im v = some (.base (.JALR .x0 .x6 off)) :=
    (CodeAt.fetch_at go 0 _ rfl v (by simpa using pos)).trans (by cases fail <;> rfl)
  let toPC := if fail then pc+296 else pc+188
  have step : ordinaryStep v (.base (.JALR .x0 .x6 off)) = some (v.setPC toPC) := by
    cases fail
    · simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,off,
        toPC,r,signExtend12]
      exact congrArg v.setPC al.1
    · have eq : pc+188+108 = pc+296 := BitVec.add_assoc _ _ _
      simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,off,
        toPC,r,signExtend12]
      change v.setPC ((pc+188+108) &&& ~~~1#64) = _
      rw [eq,al.2]; rfl
  exact ⟨_,st.trans (Steps.step fetch step (Steps.refl _)),rfl,mem⟩

variable {p : Parts} {sk : SecretKey} {msg : Message} {top : Scheme.Top}
    {x : BitVec 256} {fuel : Nat} {sharedPC : Word}

structure Linked (p : Parts) (pc sharedPC : Word) (l : Fin 3) (prepA prepR m1 m2 : BitVec 32) : Prop where
  driver : CodeAt p.image pc (FreshRows.driver l 0x0d80006f#32 prepA prepR)
  store : CodeAt p.image (pc+188) (code l m1 m2)
  read : CodeAt p.image sharedPC FreshRows.reread
  yes : CodeAt p.image (sharedPC+60) (route false)
  no : CodeAt p.image (sharedPC+72) (route true)
  align : Aligned pc
  winJump : ∃ d, decodeInstruction p.win = some (.base (.JAL .x0 d)) ∧ 0x26d0 + signExtend21 d = sharedPC
  failJump : ∃ d, decodeInstruction p.fail = some (.base (.JAL .x0 d)) ∧ 0x2338 + signExtend21 d = sharedPC+72
  startJump : ∃ d, decodeInstruction (p.exit l) = some (.base (.JAL .x0 d)) ∧
    Starts.pc (layer l) 128 + signExtend21 d = pc

theorem linked {prepA prepR m1 m2 : BitVec 32} (body : CodeAt p.image pc (stage l prepA prepR m1 m2))
    (tail : CodeAt p.image sharedPC shared)
    (win : ∃ d, decodeInstruction p.win = some (.base (.JAL .x0 d)) ∧ 0x26d0 + signExtend21 d = sharedPC)
    (fail : ∃ d, decodeInstruction p.fail = some (.base (.JAL .x0 d)) ∧ 0x2338 + signExtend21 d = sharedPC+72)
    (start : ∃ d, decodeInstruction (p.exit l) = some (.base (.JAL .x0 d)) ∧
      Starts.pc (layer l) 128 + signExtend21 d = pc) : Linked p pc sharedPC l prepA prepR m1 m2 := by
  obtain ⟨driver,store⟩ := split_code body
  rw [Fold91.next,FreshRows.driver_length] at store
  obtain ⟨read,r⟩ := split_code tail
  change CodeAt p.image (sharedPC+60) _ at r
  obtain ⟨yes,no⟩ := split_code r
  change CodeAt p.image (sharedPC+60+12) _ at no
  rw [BitVec.add_assoc] at no
  have al : Aligned pc := by
    have := body.2.1
    constructor <;> apply bv_and_not_one_of_even <;> rw [BitVec.toNat_add]
    · change (pc.toNat+188)%2^64%2 = 0; omega
    · change (pc.toNat+296)%2^64%2 = 0; omega
  exact ⟨driver,store,read,yes,no,al,win,fail,start⟩

theorem fail_at (fit : p.Fits) : CodeAt p.image 0x2338 [p.fail] := by
  have bound : 1815+p.tail.length < 2^32 := by
    have := fit.limit
    unfold MAX_PROGRAM_BYTES at this
    rw [p.length]; omega
  refine p.lift_at ?_ (by decide)
  exact (Sr.UO.Retry.Lower.linked p.scan p.batch Starts.bootJump p.fail p.win p.tail p.extra
    fit.space bound).2.2.2.2.2.1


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

def result (pc : Word) (l : Fin 3) (gd : GoodDigest) (j : Nat) (cache : PrefixCache)
    (t : MachineState) : Answer → Prop
  | none => t.pc = pc+296 ∧ Resume.Pending t j cache
  | some (win,active,next) =>
    t.pc = pc+292 ∧ Resume.Pending t j next ∧ (∀ k < l.val, (wins k next.wins).length ≤ j) ∧
    (∃ i < 26, t.getReg .x20 = w (recordAt l i) ∧ WinAt t l i (htTree l gd.pos.nat) win) ∧
    Fold91.Trace.Recorded (layer l) (gd.pos.leafAt l) active t

def budget (l : Fin 3) := FreshRows.treeBudget l + 16 + 41110

structure Finished (p : Parts) (pc : Word) (l : Fin 3) (gd : GoodDigest) (sk : SecretKey)
    (msg : Message) (top : Scheme.Top) (x : BitVec 256) (fuel i j : Nat) (cache : PrefixCache)
    (s t : MachineState) (y : Answer) (c : ExecCost) : Prop where
  cycles : c.cycles ≤ SFit.fresh l + Sr.UO.Retry.Lower.price (layer l)
  frame : MemEqOutside (effects l cache) s t
  checkpoint : Resume.Saved p t sk msg top x fuel i j gd.pos
  digest : DigMem t gd
  out : result pc l gd j cache t y

theorem work_keep (fit : p.Fits) (mem : MemEqOutside (FreshRows.workFrame l) s t)
    (sv : Resume.Saved p s sk msg top x fuel i j gd.pos) (a : Ready s j l cache) :
    Resume.Saved p t sk msg top x fuel i j gd.pos ∧ Ready t j l cache := by
  obtain ⟨keep,pref⟩ := FreshRows.tree_keep (gd := gd) fit mem sv a.1.prefixAt
  exact ⟨keep,⟨pref,a.1.one,a.1.zero⟩,a.2⟩

theorem failure (fit : p.Fits) {prepA prepR m1 m2 : BitVec 32} (hc : Linked p pc sharedPC l prepA prepR m1 m2) (hp : s.pc = 0x2338)
    (tag : s.getMem 0x1a040 = pc+188) :
    ∃ t, Steps p.image s 4 4 t ∧ t.pc = pc+296 ∧ ∀ q, t.getMem q = s.getMem q := by
  obtain ⟨d,dec,dst⟩ := hc.failJump
  have jump := Sr.UO.Retry.jump (fail_at fit) d dec hp
  rw [dst] at jump
  obtain ⟨v,st,pos,mem⟩ := route_run (s := s.setPC (sharedPC+72)) true hc.no rfl tag hc.align
  exact ⟨_,jump.trans st,pos,mem⟩

theorem yes_run (hm : MoveAt p.image) {prepA prepR m1 m2 : BitVec 32} {e1 e2 : BitVec 21}
    (hc : Linked p pc sharedPC l prepA prepR m1 m2)
    (dec1 : decodeInstruction m1 = some (.base (.JAL .x1 e1)))
    (t1 : pc + 188 + 80 + signExtend21 e1 = 0x510c)
    (dec2 : decodeInstruction m2 = some (.base (.JAL .x1 e2)))
    (t2 : pc + 188 + 100 + signExtend21 e2 = 0x510c)
    (hp : s.pc = sharedPC+60) (tag : s.getMem 0x1a040 = pc+188)
    (dg : DigMem s gd) (hn : n < 26) (size : cell s (count l) = w n)
    (a : PairAt s 0x60000 (htShape l) win.pair) (ok : WotsOK (l.val+1) win.word)
    (digitsAt : WDigs s win.word (htL (l.val+1))) :
    ∃ t, Steps p.image s (3+cost l) (3+(cost l+3)) t ∧ t.pc = pc+292 ∧
      t.getReg .x20 = w (recordAt l n) ∧ MemEqOutside (frame l n) s t ∧
      cell t (count l) = w (n+1) ∧ WinAt t l n (htTree l gd.pos.nat) win := by
  obtain ⟨v,st,pos,m⟩ := route_run false hc.yes hp tag hc.align
  have pair : PairAt v 0x60000 (htShape l) win.pair :=
    Release.pair (a := 0x60000) (b := 0x60000) (by omega) (fun _ _ => m _) a
  have t1' : pc + 188 + 80 + signExtend21 e1 = 0x510c := t1
  have t2' : pc + 188 + 100 + signExtend21 e2 = 0x510c := t2
  obtain ⟨u,last,endAt,addr,mem,num,h⟩ := write_run hm hc.store dec1 t1' dec2 t2' pos
    (Winner.digest_keep dg (fun q _ _ => m q)) hn ((m _).trans size) pair ok
    (fun k hk => (m _).trans (digitsAt k hk))
  exact ⟨_,st.trans last,endAt.trans (BitVec.add_assoc pc 188 104),addr,
    fun q hq => (mem q hq).trans (m q),num,h⟩

theorem stage_cost (l : Fin 3) : cost l + 6 ≤ 41110 ∧ SFit.hit l + 1 ≤ SFit.fresh l := by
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
    (fit : p.Fits) (hm : MoveAt p.image) {prepA prepR m1 m2 : BitVec 32} {e1 e2 : BitVec 21}
    (hc : Linked p pc sharedPC l prepA prepR m1 m2)
    (dec1 : decodeInstruction m1 = some (.base (.JAL .x1 e1)))
    (t1 : pc + 188 + 80 + signExtend21 e1 = 0x510c)
    (dec2 : decodeInstruction m2 = some (.base (.JAL .x1 e2)))
    (t2 : pc + 188 + 100 + signExtend21 e2 = 0x510c) (cap : j ≤ REJ_CAP)
    (tag : s.getMem 0x1a040 = pc+188) (sv : Resume.Saved p s sk msg top x fuel i j gd.pos)
    (a : Ready s j l cache) (q : FreshRows.Queried l gd cr (sharedPC+60) s t y c)
    (ok : ∀ pair ans, y.top = some (pair,ans) →
      WotsOK (l.val+1) ((decodeHWotsTarget (l.val+1) cr ans).getD [])) :
    ∃ k cyc u, k ≤ 41110 ∧ Steps p.image t k cyc u ∧
      Finished p pc l gd sk msg top x fuel i j cache s u (choose gd.pos l cr cache y)
        (c.add ⟨k,cyc,0,0⟩) := by
  obtain ⟨checkpoint,r⟩ := work_keep (gd := gd) fit q.frame sv a
  have ptr := (tag_keep q.frame).trans tag
  have out := q.out
  have costBound := q.cycles
  unfold choose
  cases eq : y.top with
  | none =>
    rw [eq] at out
    obtain ⟨u,st,pos,mem⟩ := failure fit hc out.1 ptr
    have old := r.1
    refine ⟨4,4,_,by decide,st,?_,?_,checkpoint.keep fit (fun q _ => mem q),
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
    obtain ⟨u,st,pu,addr,mem,num,h⟩ := yes_run (win := win) hm hc dec1 t1 dec2 t2 pos ptr q.digest hn
      (r.1.prefixAt.win l l.isLt).2.1 atPair (ok pair ans eq) digs
    obtain ⟨next,lower⟩ := commit r cap rfl mem num h
    obtain ⟨sv',dg',act'⟩ := after_write fit hn mem checkpoint q.digest q.saved
    have bill := (stage_cost l).1
    refine ⟨_,_,_,by omega,st,?_,?_,sv',dg',pu,next,lower,⟨n,hn,addr,h⟩,act'⟩
    · simp only [ExecCost.add]; omega
    · intro d hd
      simp only [effects,List.forall_mem_append] at hd
      exact (mem d hd.2).trans (q.frame d hd.1.1)

theorem cached_finish {y : Answer} {c : ExecCost}
    (fit : p.Fits) {prepA prepR m1 m2 : BitVec 32} (hc : Linked p pc sharedPC l prepA prepR m1 m2)
    (sv : Resume.Saved p s sk msg top x fuel i j gd.pos)
    (dg : DigMem s gd) (a : Ready s j l cache)
    (q : Winner.Hit pc s t l (htTree l gd.pos.nat) (gd.pos.leafAt l) win cache y c) :
    ∃ u, Steps p.image t 1 1 u ∧
      Finished p pc l gd sk msg top x fuel i j cache s u y (c.add ⟨1,1,0,0⟩) := by
  obtain ⟨pos,⟨_,cy,mem⟩,⟨k,hk,ptr,winner⟩,⟨act,rfl,active⟩,_⟩ := q
  have branch := (FreshRows.both_at (FreshRows.driver_at hc.driver).1).2.1
  have step := Sr.UO.Retry.jump branch 216 rfl pos
  have ne : l.val ≠ 3 := by omega
  have := FreshRows.slab_room l
  let u := t.setPC (pc+76+signExtend21 216)
  have keep : MemEqOutside (SFit.treeFrame l true) s u := mem
  have pref := a.1.prefixAt.keep (t := u) (by
    intro d hd
    apply keep
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp [SFit.treeFrame,ne]; omega)
  refine ⟨u,step,?_,?_,sv.keep fit ?_,Winner.digest_keep dg ?_,?_,
    ⟨pref,a.1.one,a.1.zero⟩,fun d hd => a.2 d (by omega),⟨k,hk,ptr,?_⟩,?_⟩
  · have := (stage_cost l).2
    change c.cycles ≤ SFit.hit l at cy
    simp only [ExecCost.add]; omega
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
  · exact BitVec.add_assoc pc 76 216
  · exact ⟨winner.bound,winner.key,
      Release.pair (a := heap l k) (b := heap l k) (s := t) (by omega) (fun _ _ => rfl) winner.pair,
      winner.size,winner.digit⟩
  · exact FreshRows.recorded_keep (s := t) (fun _ _ _ => rfl) active

/-- Both branches return x20 pointing at the selected record. On failure
the caller jumps to the ban code with all earlier wins still present. -/
theorem signTree_run (fit : p.Fits) (hpSub : Winner.PrepAt p.image) (hm : MoveAt p.image)
    {prepA prepR m1 m2 : BitVec 32} {eA eR e1 e2 : BitVec 21}
    (hc : Linked p pc sharedPC l prepA prepR m1 m2)
    (decA : decodeInstruction prepA = some (.base (.JAL .x1 eA)))
    (tA : pc + 68 + signExtend21 eA = Winner.prepPC l)
    (decR : decodeInstruction prepR = some (.base (.JAL .x1 eR)))
    (tR : pc + 88 + signExtend21 eR = Winner.prepPC l)
    (dec1 : decodeInstruction m1 = some (.base (.JAL .x1 e1)))
    (t1 : pc + 188 + 80 + signExtend21 e1 = 0x510c)
    (dec2 : decodeInstruction m2 = some (.base (.JAL .x1 e2)))
    (t2 : pc + 188 + 100 + signExtend21 e2 = 0x510c) (cap : j ≤ REJ_CAP)
    (hp : s.pc = Starts.pc (layer l)) (base : s.getReg .x3 = w (dataBase p.runtime))
    (tr : s.getReg .x18 = w (htTree l gd.pos.nat)) (tag : s.getMem 0x1a040 = pc+188)
    (sv : Resume.Saved p s sk msg top x fuel i j gd.pos) (dg : DigMem s gd)
    (a : Ready s j l cache) (up : Node)
    (carry : s.getMem 0x1a038 = w (auth0Strip (l.val+1) up).2) :
    SimRun p.image s (signTreeS (againU fullUP) (skSeedOf sk) gd.pos l up cache)
      (budget l) (Finished p pc l gd sk msg top x fuel i j cache s) := by
  obtain ⟨d,dec,dst⟩ := hc.startJump
  cases hit : cache.wins.lookup (l.val,htTree l gd.pos.nat) with
  | some win =>
    have call := Winner.cached_run fit hpSub (FreshRows.both_at (FreshRows.driver_at hc.driver).1).1
      decA tA d dec dst hp sv.inp base tr dg a.1.prefixAt hit up
    refine (SimRun.then_steps_var (M := 1)
      (Q := Finished p pc l gd sk msg top x fuel i j cache s) call ?_).conseq ?_
      (fun _ _ _ h _ => h)
    · intro t y c q _
      obtain ⟨u,step,h⟩ := cached_finish fit hc sv dg a q
      exact ⟨1,1,_,le_rfl,step,h⟩
    · have := (stage_cost l).2
      unfold budget FreshRows.treeBudget; omega
  | none =>
    obtain ⟨off,jump,target⟩ := hc.winJump
    have lt : 0 < htCarryT (l.val+1) := by fin_cases l <;> decide
    have call := FreshRows.again_run hc.read off jump target fit hpSub hc.driver decR tR d dec dst hp sv.inp
      base tr dg a.1.prefixAt hit carry (Nat.mod_lt _ lt)
    rw [miss_eq (l := l) _ _ hit]
    refine SimRun.then_steps_var ((call.inv (valid _ _ _ _ _ _ _ l.isLt)).map _) ?_
    rintro t _ c ⟨y,⟨q,ok⟩,rfl⟩ _
    exact fresh_finish fit hm hc dec1 t1 dec2 t2 cap tag sv a q ok

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Store
