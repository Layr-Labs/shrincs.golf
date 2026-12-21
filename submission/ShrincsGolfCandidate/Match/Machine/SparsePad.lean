-- Modified 2026-12-21 (Yukon, S4b: four runs identical in the three Row blocks (carry residue+save, setup tag/stack, the driver's carry and tree-word loads, the stage tail) become calls to one shared copy at 0x4c00; the rows are packed from 0x47ac and the image end's `setup` and `carryCode` (49 words) move into the freed words at 0x4c98; signer 21844 -> 21648 bytes; ours): stage `code` = head + pointers (8) + `callA` to `aBody` (0x4c50: count bump, publish, copies, digit pointers with x13); `AAt`; `write_run` cost + 3 / + 6 and pc + 76; stage 63 words; store at +176, hit/miss at +252/+256, the fail route `jalr 80(x6)`; the hit branch `j +176`; `Linked` carries `dAt`/`aAt`.
-- Modified 2026-12-21 (Yukon, S4a: the four layer drivers share one NTT front and one scatter routine (132 -> 81 words); the image's last 38 words (twins tail, walk enter/return block, twins words 0..20) move into the freed words at 0x3888, the twins check's three far branches through jumps at 0x3920; signer 21996 -> 21844 bytes; ours): layer exits at `Starts.pc l 56`; `p.length` takes `Fits.mlen`.
-- Yukon, C18: the signer's fallback calls the lazy walk's pieces (idea: RKursatV, submission 979dcf0d, change 18); the signer relinked -368 B (ours)
-- Modified 2026-12-20 (Yukon, R3B: site 1's unrolled init calls the shared init; the shared init's stores as a loop; the signer relinked -116 B; ours)
-- Modified 2026-12-20 (Yukon, R3A: dead/no-op words removed (C: decoder words 51..57; parent; D) and the signer relinked -72 B; ours)
-- Modified 2026-12-20 (Yukon, F1: signer fallback cut 1, the signer's schedule becomes a copy of the keygen's `scheduleK` (K schedule proofs restored from our U2 tree; xori fold in the copy, xori idea: gunjoh001, submission 9261ebb4) and the signer is relinked -180 B; ours)
-- Modified 2026-12-20 (Yukon, XO: the signer's slot pair `xori x7,x7,4; add x6,x6,x7` becomes `xori x6,x28,4` at its 6 sites (SrRead.indexCode 14 -> 13 words) and the signer is relinked; idea: gunjoh001, submission 9261ebb4 (peephole), relink ours)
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

def pointers (l : Fin 3) : List (BitVec 32) :=
  [0x027f0333,0x01f30a33,![0x00b805b7,0x00b885b7,0x00b985b7] l,
   0x006585b3,0x00060537,![0x00068637,0x00070637,0x00068637] l,
   0x00018237,![0x04020213,0x04820213,0x05020213] l]
def publish : List (BitVec 32) := [0x012a3023,0x01e23023]
/-- Yukon S4b: the rows' common tail (count bump, publish, the two copies, the digit pointers) is the shared `aBody`
at 0x4c50; each row passes the digit count's byte length (`8 * htL`) in x13 and calls it. -/
def callA (l : Fin 3) : List (BitVec 32) :=
  [![0x0b000693,0x0a800693,0x0b000693] l] ++ [![0x05c000ef,0x1d0000ef,0x344000ef] l]
def offA (l : Fin 3) : BitVec 21 := ![0x05c#21,0x1d0#21,0x344#21] l
def digitsA : List (BitVec 32) := [0x00001537,0x26050513,0x008a0593,0x00d50633]
def aBody : List (BitVec 32) := [0x001f0f13#32] ++ (publish ++ (Release.moveCode ++ (digitsA ++
    (Release.moveCode ++ [0x00008067#32]))))
def code (l : Fin 3) := Winner.head l ++ (pointers l ++ callA l)

theorem length (l : Fin 3) : (code l).length = 19 := rfl
shrincs_block ptr0 := symRun {} (pointers 0) 0x1000#64 8
shrincs_block ptr1 := symRun {} (pointers 1) 0x1000#64 8
shrincs_block ptr2 := symRun {} (pointers 2) 0x1000#64 8
shrincs_block pub := symRun {} publish 0x1000#64 2
shrincs_block digA := symRun {} digitsA 0x1000#64 4
shrincs_block bumpB := symRun {} [0x001f0f13#32] 0x4c50#64 1
shrincs_block x13B0 := symRun {} ((callA 0).take 1) 0x1000#64 1
shrincs_block x13B1 := symRun {} ((callA 1).take 1) 0x1000#64 1
shrincs_block x13B2 := symRun {} ((callA 2).take 1) 0x1000#64 1

/-- Yukon S4b: where a row's call to `aBody` lands and returns. -/
structure AAt (im : Image) (pc : Word) (l : Fin 3) : Prop where
  body : CodeAt im 0x4c50 aBody
  place : pc+72+signExtend21 (offA l) = 0x4c50
  al : (pc+72+4#64) &&& ~~~1#64 = pc+76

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
    ∃ t, Steps im s 8 11 t ∧ t.pc = pc+32 ∧ t.getReg .x10 = 0x60000 ∧ t.getReg .x11 = w (heap l n) ∧
      t.getReg .x12 = w (0x60000+8*Release.words l) ∧ t.getReg .x20 = w (recordAt l n) ∧
      t.getReg .x18 = w tree ∧ t.getReg .x4 = w (count l) ∧ t.getReg .x30 = w n ∧
      ∀ q, t.getMem q = s.getMem q := by
  have addr : s.getReg .x30 * s.getReg .x7 + s.getReg .x31 = w (recordAt l n) := by
    rw [len,stride,ptr,w,w,w,w,bv_ofNat_mul,bv_ofNat_add]
    congr 1
    unfold recordAt base SFit.retry; omega
  have dest : s.getReg .x30 * s.getReg .x7 + w (heap l 0) = w (heap l n) := by
    rw [len,stride,w,w,w,w,bv_ofNat_mul,bv_ofNat_add]
    congr 1
    unfold heap base SFit.retry; omega
  fin_cases l
  · exact ⟨_,symRun_reloc ptr0 rfl hc s hp trivial,bv_reloc_pc0 pc 32,
      rfl,dest,rfl,addr,key,rfl,len,fun _ => rfl⟩
  · exact ⟨_,symRun_reloc ptr1 rfl hc s hp trivial,bv_reloc_pc0 pc 32,
      rfl,dest,rfl,addr,key,rfl,len,fun _ => rfl⟩
  · exact ⟨_,symRun_reloc ptr2 rfl hc s hp trivial,bv_reloc_pc0 pc 32,
      rfl,dest,rfl,addr,key,rfl,len,fun _ => rfl⟩

theorem digitsA_run (hc : CodeAt im pc digitsA) (hp : s.pc = pc)
    (addr : s.getReg .x20 = w (recordAt l n)) (len : s.getReg .x13 = w (8*htL (l.val+1))) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = pc+16 ∧ t.getReg .x10 = 0x1260 ∧
      t.getReg .x11 = w (recordAt l n+8) ∧ t.getReg .x12 = w (0x1260+8*htL (l.val+1)) ∧
      t.getReg .x20 = w (recordAt l n) ∧ RegsPreserved [.x10,.x11,.x12] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  have dst : s.getReg .x20 + 8#64 = w (recordAt l n+8) := by rw [addr]; exact bv_ofNat_add _ 8
  have stop : (0x1260#64 : Word) + s.getReg .x13 = w (0x1260+8*htL (l.val+1)) := by
    rw [len]; exact bv_ofNat_add _ _
  refine ⟨_,symRun_reloc digA rfl hc s hp trivial,bv_reloc_pc0 pc 16,rfl,dst,?_,addr,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_getReg]
  simp only [digA.res,RegFile.get,E.eval,BinOp.eval]
  rw [len,w,w,BitVec.add_comm]; exact bv_ofNat_add _ _

theorem publish_run (hc : CodeAt im pc publish) (hp : s.pc = pc)
    (hi : n < 26) (a : Args l n tree s) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = pc+8 ∧ Args l n tree t ∧
      cell t (count l) = w (n+1) ∧ cell t (recordAt l n) = w tree ∧
      (∀ q, q ≠ w (count l) → q ≠ w (recordAt l n) → t.getMem q = s.getMem q) ∧ RegsPreserved [] s t := by
  have ne : w (recordAt l n) ≠ w (count l) := by
    unfold recordAt base SFit.retry count
    exact Resume.distinct (by omega) (by omega) (by omega)
  refine ⟨_,symRun_reloc pub rfl hc s hp ?_,bv_reloc_pc0 pc 8,⟨a.src,a.dst,a.stop,a.addr,a.key,a.num,a.size⟩,?_,?_,?_,
    SymState.regsPreserved rfl s _⟩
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

theorem setup_run (hc : CodeAt im pc (Winner.head l ++ pointers l))
    (hp : s.pc = pc) (dg : DigMem s gd) (size : cell s (count l) = w n) :
    ∃ t, Steps im s 17 20 t ∧ t.pc = pc+68 ∧ t.getReg .x10 = 0x60000 ∧ t.getReg .x11 = w (heap l n) ∧
      t.getReg .x12 = w (0x60000+8*Release.words l) ∧ t.getReg .x20 = w (recordAt l n) ∧
      t.getReg .x18 = w (htTree l gd.pos.nat) ∧ t.getReg .x4 = w (count l) ∧ t.getReg .x30 = w n ∧
      ∀ q, t.getMem q = s.getMem q := by
  obtain ⟨head,ptr⟩ := split_code hc
  change CodeAt im (pc+36) _ at ptr
  obtain ⟨u,st,pu,_,mem,key,_,num,addr,stride⟩ := Winner.head_run head hp dg
  obtain ⟨v,uv,pv,x10,x11,x12,x20,x18,x4,x30,mv⟩ := pointers_run ptr pu key (num.trans size) addr stride
  change v.pc = pc+36+32 at pv
  rw [BitVec.add_assoc] at pv
  exact ⟨_,st.trans uv,pv,x10,x11,x12,x20,x18,x4,x30,fun q => (mv q).trans (mem q)⟩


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


def cost (l : Nat) := 20 + 5*Release.words l + 4 + 5*htL (l+1)

theorem write_run (hc : CodeAt im pc (code l)) (hA : AAt im pc l) (hp : s.pc = pc)
    (dg : DigMem s gd) (hn : n < 26) (size : cell s (count l) = w n)
    (a : PairAt s 0x60000 (htShape l) win.pair) (ok : WotsOK (l.val+1) win.word)
    (digitsAt : WDigs s win.word (htL (l.val+1))) :
    ∃ t, Steps im s (cost l+3) (cost l+6) t ∧ t.pc = pc+76 ∧
      t.getReg .x20 = w (recordAt l n) ∧ MemEqOutside (frame l n) s t ∧
      cell t (count l) = w (n+1) ∧ WinAt t l n (htTree l gd.pos.nat) win := by
  have hc' : CodeAt im pc ((Winner.head l ++ pointers l) ++ callA l) := by rw [List.append_assoc]; exact hc
  obtain ⟨head,callw⟩ := split_code hc'
  change CodeAt im (pc+68) _ at callw
  obtain ⟨xw,jw⟩ := split_code callw
  change CodeAt im (pc+68+4) _ at jw
  obtain ⟨bump,r⟩ := split_code hA.body
  change CodeAt im (0x4c50+4) _ at r
  obtain ⟨pubAt,r⟩ := split_code r
  change CodeAt im (0x4c50+4+8) _ at r
  obtain ⟨move,r⟩ := split_code r
  change CodeAt im (0x4c50+4+8+20) _ at r
  obtain ⟨args,r⟩ := split_code r
  change CodeAt im (0x4c50+4+8+20+16) _ at r
  obtain ⟨copy,retAt⟩ := split_code r
  change CodeAt im (0x4c50+4+8+20+16+20) _ at retAt
  obtain ⟨u0,s0,p0,x10,x11,x12,x20,x18,x4,x30,m0⟩ := setup_run head hp dg size
  obtain ⟨u1,s1,p1,x13,r1,m1⟩ : ∃ u1, Steps im u0 1 1 u1 ∧ u1.pc = pc+68+4 ∧
      u1.getReg .x13 = w (8*htL (l.val+1)) ∧ RegsPreserved [.x13] u0 u1 ∧ ∀ q, u1.getMem q = u0.getMem q := by
    fin_cases l
    · exact ⟨_,symRun_reloc x13B0 rfl xw u0 p0 trivial,bv_reloc_pc0 (pc+68) 4,
        rfl,SymState.regsPreserved rfl u0 _,fun _ => rfl⟩
    · exact ⟨_,symRun_reloc x13B1 rfl xw u0 p0 trivial,bv_reloc_pc0 (pc+68) 4,
        rfl,SymState.regsPreserved rfl u0 _,fun _ => rfl⟩
    · exact ⟨_,symRun_reloc x13B2 rfl xw u0 p0 trivial,bv_reloc_pc0 (pc+68) 4,
        rfl,SymState.regsPreserved rfl u0 _,fun _ => rfl⟩
  have dec : fetch im u1 = some (.base (.JAL .x1 (offA l))) := by
    rw [CodeAt.fetch_at jw 0 _ rfl u1 (by rw [p1]; exact (BitVec.add_zero _).symm)]
    fin_cases l <;> rfl
  have s2 := Steps.of_jal_ra dec
  set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 (offA l)) with hu2
  have p2 : u2.pc = 0x4c50 := by
    rw [hu2]; change u1.pc + signExtend21 (offA l) = _
    rw [p1,show pc+68+4 = pc+72 from BitVec.add_assoc _ _ _]; exact hA.place
  have r2 : RegsPreserved [.x1] u1 u2 := fun r hr => by
    rw [hu2]; exact ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.jal_getReg_ne _ _ _ (by simpa using hr)
  have ra2 : u2.getReg .x1 &&& ~~~1#64 = pc+76 := by
    rw [hu2,ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.jal_getReg_x1,p1,show pc+68+4 = pc+72 from BitVec.add_assoc _ _ _]; exact hA.al
  have s3 := symRun_sound bumpB bump u2 p2 trivial
  set u3 := bumpB.res.toState u2 with hu3
  have r3 : RegsPreserved [.x30] u2 u3 := SymState.regsPreserved rfl u2 _
  have m3 : ∀ q, u3.getMem q = u2.getMem q := SymState.memEq_of_nil rfl u2 _
  have p3 : u3.pc = 0x4c50+4 := by rw [hu3,Result.toState_pc]; rfl
  have k03 (r : Reg) (hr : r ∉ [.x13,.x1,.x30]) : u3.getReg r = u0.getReg r :=
    (r3 r (by simp at hr ⊢; tauto)).trans ((r2 r (by simp at hr ⊢; tauto)).trans (r1 r (by simp at hr ⊢; tauto)))
  have m03 : ∀ q, u3.getMem q = s.getMem q := fun q => by
    rw [m3,hu2,ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.jal_getMem,m1,m0]
  have args3 : Args l n (htTree l gd.pos.nat) u3 := by
    refine ⟨(k03 .x10 (by decide)).trans x10,(k03 .x11 (by decide)).trans x11,
      (k03 .x12 (by decide)).trans x12,(k03 .x20 (by decide)).trans x20,
      (k03 .x18 (by decide)).trans x18,(k03 .x4 (by decide)).trans x4,?_⟩
    rw [hu3,Result.toState_getReg]
    simp only [bumpB.res,RegFile.get,E.eval,BinOp.eval]
    rw [r2 .x30 (by decide),r1 .x30 (by decide),x30]
    exact bv_ofNat_add n 1
  obtain ⟨u,s4,pu,reg,num,key,mem4,r4⟩ := publish_run pubAt p3 hn args3
  have mem : ∀ q, q ≠ w (count l) → q ≠ w (recordAt l n) → u.getMem q = s.getMem q :=
    fun q h g => (mem4 q h g).trans (m03 q)
  have x13u : u.getReg .x13 = w (8*htL (l.val+1)) :=
    (r4 .x13 (by decide)).trans ((r3 .x13 (by decide)).trans ((r2 .x13 (by decide)).trans x13))
  have x1u : u.getReg .x1 &&& ~~~1#64 = pc+76 := by
    rw [r4 .x1 (by decide),r3 .x1 (by decide)]; exact ra2
  have su := (((s0.trans s1).trans s2).trans s3).trans s4
  change u.pc = 0x4c50+4+8 at pu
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
    Release.save_retry (i := n) (by change n ≤ 25; omega) l.isLt move pu reg.src reg.dst reg.stop orig
  obtain ⟨z,vz,pz,src,dst,stop,addr,rz,mz⟩ :=
    digitsA_run args pv ((rv _ (by decide)).trans reg.addr) ((rv _ (by decide)).trans x13u)
  obtain ⟨t,zt,pt,rt,mt,cp⟩ := Release.move_run (a := 0x1260) (n := htL (l.val+1))
    copy pz pos src dst stop (by decide) (by omega) (.inl (by omega))
    (by unfold MEMORY_BYTES; omega) (by unfold MEMORY_BYTES; omega)
  have last (d : Nat) (hd : d ≤ recordAt l n) : cell t d = cell v d := by
    refine (mt _ ?_).trans (mz _)
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp; omega
  have mid (d : Nat) (hd : d < heap l n ∨ d = recordAt l n) : cell v d = cell u d := by
    apply mv
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp; omega
  have shape := (wots_cut (by omega) _).mp ok
  have back := Steps.of_ret retAt 0 rfl t (by rw [pt]; exact (BitVec.add_zero _).symm)
  have x1t : t.getReg .x1 &&& ~~~1#64 = pc+76 := by
    rw [rt .x1 (by decide),rz .x1 (by decide),rv .x1 (by decide)]; exact x1u
  rw [x1t] at back
  have steps := (((su.trans uv).trans vz).trans zt).trans back
  have steps' := steps.of_eq (k' := cost l+3) (c' := cost l+6) (by unfold cost; simp only [bumpB.res]; omega)
    (by unfold cost; simp only [bumpB.res]; omega)
  refine ⟨_,steps',rfl,(rt _ (by decide)).trans addr,?_,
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
    change cell t _ = _
    rw [show recordAt l n + 8*(1+k) = recordAt l n+8+8*k by omega,cp k hk]
    refine (mz _).trans ((mid _ (by omega)).trans ((keep _ (by omega)).trans ?_))
    have dig := digitsAt k hk
    unfold S2795.Machine.Img.ADDR_WOTS_DIGS at dig
    rw [bv_ofNat_add] at dig
    exact dig


def load : List (BitVec 32) := [0x0001a337,0x04033303]
def route (fail : Bool) := load ++ [if fail then 0x05030067#32 else 0x00030067]
def shared := FreshRows.reread ++ (route false ++ route true)
def stage (l : Fin 3) := FreshRows.driver l 0x0b00006f ++ code l

theorem lengths (l : Fin 3) : (stage l).length = 63 ∧ shared.length = 21 := by
  rw [stage,List.length_append,FreshRows.driver_length,length]
  exact ⟨rfl,rfl⟩

shrincs_block loadBlock := symRun {} load 0x1000#64 2

def Aligned (pc : Word) :=
  ((pc+176) &&& ~~~1#64) = pc+176 ∧ ((pc+256) &&& ~~~1#64) = pc+256

theorem route_run {entry : Word} (fail : Bool) (hc : CodeAt im entry (route fail))
    (hp : s.pc = entry) (tag : s.getMem 0x1a040 = pc+176) (al : Aligned pc) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = (if fail then pc+256 else pc+176) ∧
      ∀ q, t.getMem q = s.getMem q := by
  obtain ⟨head,go⟩ := split_code hc
  change CodeAt im (entry+8) _ at go
  have pre : ∃ t, Steps im s 2 2 t ∧ t.pc = entry+8 ∧ t.getReg .x6 = pc+176 ∧
      ∀ q, t.getMem q = s.getMem q :=
    ⟨_,symRun_reloc loadBlock rfl head s hp (by simp only [Result.obligs,loadBlock.res,Oblig.all]),
      bv_reloc_pc0 entry 8,tag,fun _ => rfl⟩
  obtain ⟨v,st,pos,r,mem⟩ := pre
  let off := if fail then 80#12 else 0#12
  have fetch : fetch im v = some (.base (.JALR .x0 .x6 off)) :=
    (CodeAt.fetch_at go 0 _ rfl v (by simpa using pos)).trans (by cases fail <;> rfl)
  let toPC := if fail then pc+256 else pc+176
  have step : ordinaryStep v (.base (.JALR .x0 .x6 off)) = some (v.setPC toPC) := by
    cases fail
    · simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,off,
        toPC,r,signExtend12]
      exact congrArg v.setPC al.1
    · have eq : pc+176+80 = pc+256 := BitVec.add_assoc _ _ _
      simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,off,
        toPC,r,signExtend12]
      change v.setPC ((pc+176+80) &&& ~~~1#64) = _
      rw [eq,al.2]; rfl
  exact ⟨_,st.trans (Steps.step fetch step (Steps.refl _)),rfl,mem⟩

variable {p : Parts} {sk : SecretKey} {msg : Message} {top : Scheme.Top}
    {x : BitVec 256} {fuel : Nat} {sharedPC : Word}

structure Linked (p : Parts) (pc sharedPC : Word) (l : Fin 3) : Prop where
  driver : CodeAt p.image pc (FreshRows.driver l 0x0b00006f)
  store : CodeAt p.image (pc+176) (code l)
  read : CodeAt p.image sharedPC FreshRows.reread
  yes : CodeAt p.image (sharedPC+60) (route false)
  no : CodeAt p.image (sharedPC+72) (route true)
  sharedInit : CodeAt p.image 0x4d5c Winner.helpers
  hitPC : pc+68 = Winner.callPC l false
  freshPC : pc+88 = Winner.callPC l true
  align : Aligned pc
  /-- Yukon S4b: the shared subroutines the stage calls. -/
  dAt : FreshRows.DAt p.image (pc+120) l
  aAt : AAt p.image (pc+176) l
  winJump : ∃ d, decodeInstruction p.win = some (.base (.JAL .x0 d)) ∧ 0x26d0 + signExtend21 d = sharedPC
  failJump : ∃ d, decodeInstruction p.fail = some (.base (.JAL .x0 d)) ∧ 0x2338 + signExtend21 d = sharedPC+72
  startJump : ∃ d, decodeInstruction (p.exit l) = some (.base (.JAL .x0 d)) ∧
    Starts.pc (layer l) 56 + signExtend21 d = pc

theorem linked (sharedInit : CodeAt p.image 0x4d5c Winner.helpers)
    (hitPC : pc+68 = Winner.callPC l false) (freshPC : pc+88 = Winner.callPC l true)
    (body : CodeAt p.image pc (stage l)) (tail : CodeAt p.image sharedPC shared)
    (win : ∃ d, decodeInstruction p.win = some (.base (.JAL .x0 d)) ∧ 0x26d0 + signExtend21 d = sharedPC)
    (fail : ∃ d, decodeInstruction p.fail = some (.base (.JAL .x0 d)) ∧ 0x2338 + signExtend21 d = sharedPC+72)
    (start : ∃ d, decodeInstruction (p.exit l) = some (.base (.JAL .x0 d)) ∧
      Starts.pc (layer l) 56 + signExtend21 d = pc)
    (dAt : FreshRows.DAt p.image (pc+120) l) (aAt : AAt p.image (pc+176) l) : Linked p pc sharedPC l := by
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
    · change (pc.toNat+176)%2^64%2 = 0; omega
    · change (pc.toNat+256)%2^64%2 = 0; omega
  exact ⟨driver,store,read,yes,no,sharedInit,hitPC,freshPC,al,dAt,aAt,win,fail,start⟩

theorem fail_at (fit : p.Fits) : CodeAt p.image 0x2338 [p.fail] := by
  have bound : 1816+p.tail.length < 2^32 := by
    have := fit.limit
    unfold MAX_PROGRAM_BYTES at this
    rw [p.length fit.mlen]; omega
  refine p.lift_at ?_ (by rfl)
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
  | none => t.pc = pc+256 ∧ Resume.Pending t j cache
  | some (win,active,next) =>
    t.pc = pc+252 ∧ Resume.Pending t j next ∧ (∀ k < l.val, (wins k next.wins).length ≤ j) ∧
    (∃ i < 26, t.getReg .x20 = w (recordAt l i) ∧ WinAt t l i (htTree l gd.pos.nat) win) ∧
    Fold91.Trace.Recorded (layer l) (gd.pos.leafAt l) active t

def budget (l : Fin 3) := FreshRows.treeBudget l + 16 + 41100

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

theorem failure (fit : p.Fits) (hc : Linked p pc sharedPC l) (hp : s.pc = 0x2338)
    (tag : s.getMem 0x1a040 = pc+176) :
    ∃ t, Steps p.image s 4 4 t ∧ t.pc = pc+256 ∧ ∀ q, t.getMem q = s.getMem q := by
  obtain ⟨d,dec,dst⟩ := hc.failJump
  have jump := Sr.UO.Retry.jump (fail_at fit) d dec hp
  rw [dst] at jump
  obtain ⟨v,st,pos,mem⟩ := route_run (s := s.setPC (sharedPC+72)) true hc.no rfl tag hc.align
  exact ⟨_,jump.trans st,pos,mem⟩

theorem yes_run (hc : Linked p pc sharedPC l)
    (hp : s.pc = sharedPC+60) (tag : s.getMem 0x1a040 = pc+176)
    (dg : DigMem s gd) (hn : n < 26) (size : cell s (count l) = w n)
    (a : PairAt s 0x60000 (htShape l) win.pair) (ok : WotsOK (l.val+1) win.word)
    (digitsAt : WDigs s win.word (htL (l.val+1))) :
    ∃ t, Steps p.image s (3+(cost l+3)) (3+(cost l+6)) t ∧ t.pc = pc+252 ∧
      t.getReg .x20 = w (recordAt l n) ∧ MemEqOutside (frame l n) s t ∧
      cell t (count l) = w (n+1) ∧ WinAt t l n (htTree l gd.pos.nat) win := by
  obtain ⟨v,st,pos,m⟩ := route_run false hc.yes hp tag hc.align
  have pair : PairAt v 0x60000 (htShape l) win.pair :=
    Release.pair (a := 0x60000) (b := 0x60000) (by omega) (fun _ _ => m _) a
  obtain ⟨u,last,endAt,addr,mem,num,h⟩ := write_run hc.store hc.aAt pos
    (Winner.digest_keep dg (fun q _ _ => m q)) hn ((m _).trans size) pair ok
    (fun k hk => (m _).trans (digitsAt k hk))
  exact ⟨_,st.trans last,endAt.trans (BitVec.add_assoc pc 176 76),addr,
    fun q hq => (mem q hq).trans (m q),num,h⟩

theorem stage_cost (l : Fin 3) : cost l + 6 ≤ 41100 ∧ SFit.hit l + 1 ≤ SFit.fresh l := by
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
    (fit : p.Fits) (hc : Linked p pc sharedPC l) (cap : j ≤ REJ_CAP)
    (tag : s.getMem 0x1a040 = pc+176) (sv : Resume.Saved p s sk msg top x fuel i j gd.pos)
    (a : Ready s j l cache) (q : FreshRows.Queried l gd cr (sharedPC+60) s t y c)
    (ok : ∀ pair ans, y.top = some (pair,ans) →
      WotsOK (l.val+1) ((decodeHWotsTarget (l.val+1) cr ans).getD [])) :
    ∃ k cyc u, k ≤ 41100 ∧ Steps p.image t k cyc u ∧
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
    obtain ⟨u,st,pu,addr,mem,num,h⟩ := yes_run (win := win) hc pos ptr q.digest hn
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
    (fit : p.Fits) (hc : Linked p pc sharedPC l)
    (sv : Resume.Saved p s sk msg top x fuel i j gd.pos)
    (dg : DigMem s gd) (a : Ready s j l cache)
    (q : Winner.Hit pc s t l (htTree l gd.pos.nat) (gd.pos.leafAt l) win cache y c) :
    ∃ u, Steps p.image t 1 1 u ∧
      Finished p pc l gd sk msg top x fuel i j cache s u y (c.add ⟨1,1,0,0⟩) := by
  obtain ⟨pos,⟨_,cy,mem⟩,⟨k,hk,ptr,winner⟩,⟨act,rfl,active⟩,_⟩ := q
  have branch := (FreshRows.both_at (FreshRows.driver_at hc.driver).1).2.1
  have step := Sr.UO.Retry.jump branch 176 rfl pos
  have ne : l.val ≠ 3 := by omega
  have := FreshRows.slab_room l
  let u := t.setPC (pc+76+signExtend21 176)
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
  · exact BitVec.add_assoc pc 76 176
  · exact ⟨winner.bound,winner.key,
      Release.pair (a := heap l k) (b := heap l k) (s := t) (by omega) (fun _ _ => rfl) winner.pair,
      winner.size,winner.digit⟩
  · exact FreshRows.recorded_keep (s := t) (fun _ _ _ => rfl) active

theorem signTree_run (fit : p.Fits) (hc : Linked p pc sharedPC l) (cap : j ≤ REJ_CAP)
    (hp : s.pc = Starts.pc (layer l)) (base : s.getReg .x3 = w (dataBase p.runtime))
    (tr : s.getReg .x18 = w (htTree l gd.pos.nat)) (tag : s.getMem 0x1a040 = pc+176)
    (sv : Resume.Saved p s sk msg top x fuel i j gd.pos) (dg : DigMem s gd)
    (a : Ready s j l cache) (up : Node)
    (carry : s.getMem 0x1a038 = w (auth0Strip (l.val+1) up).2) :
    SimRun p.image s (signTreeS (againU fullUP) (skSeedOf sk) gd.pos l up cache)
      (budget l) (Finished p pc l gd sk msg top x fuel i j cache s) := by
  obtain ⟨d,dec,dst⟩ := hc.startJump
  cases hit : cache.wins.lookup (l.val,htTree l gd.pos.nat) with
  | some win =>
    have call := Winner.cached_run hc.sharedInit hc.hitPC fit (FreshRows.both_at (FreshRows.driver_at hc.driver).1).1
      d dec dst hp sv.inp base tr dg a.1.prefixAt hit up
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
    have call := FreshRows.again_run hc.sharedInit hc.freshPC hc.read off jump target fit hc.driver hc.dAt d dec dst hp sv.inp
      base tr dg a.1.prefixAt hit carry (Nat.mod_lt _ lt)
    rw [miss_eq (l := l) _ _ hit]
    refine SimRun.then_steps_var ((call.inv (valid _ _ _ _ _ _ _ l.isLt)).map _) ?_
    rintro t _ c ⟨y,⟨q,ok⟩,rfl⟩ _
    exact fresh_finish fit hc cap tag sv a q ok

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Store
