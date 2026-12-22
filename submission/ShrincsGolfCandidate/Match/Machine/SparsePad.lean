-- Modified 2026-12-22 (Yukon, P6c: shared Starts/PRF/desc/packet/strip/pack/memcpy routines; prepareCode[182..271] relocated into freed holes; ours): `Store.aBody` calls `memcpySub` @ `0x1410` (10w `aBodyCore`), freeing 8w hole @ `0x4c38..0x4c58` for `prepSyn1`; `Store.Linked` drops `startJump` and `signTree_run` takes `h30 : s.getReg .x30 = pc`.
-- Modified 2026-12-21 (Yukon, P5f / S-ROW-STAGE harvest: Row.body 110w holes filled with remaining ownerCode and prepareCode tail; ours)
-- Modified 2026-12-21 (Yukon, P5b / S-ROW-STAGE: shared Store.stage lookup/fresh and Carry code inside Row.body; ours)
-- Modified 2026-12-21 (Yukon, P2: S4a + S4b merge; idea: RKursatV, submission 89350212): `Starts.pc (layer l) 56`.
-- Modified 2026-12-21 (Yukon, P2b / S4b: shared stage-row runs R/S/D/A; setup and carryCode moved into Row.body; idea: RKursatV, submission 89350212)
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

def storePC (l : Fin 3) : Word := ![0x492c,0x4898,0x4828] l
def storeCall (l : Fin 3) : BitVec 32 := ![0x0f4001ef,0x188001ef,0x1f8001ef] l
def storeOff (l : Fin 3) : BitVec 21 := ![0xf4,0x188,0x1f8] l
def code (l : Fin 3) : List (BitVec 32) := [Winner.luiLayer l] ++ [storeCall l]

def ptrPre : List (BitVec 32) :=
  [0x027f0333#32,0x01f30a33#32,0x00060537#32,0x00068637#32,0x0b000693#32,0x00b805b7#32,0x00028e63#32]
def ptrMid : List (BitVec 32) := [0x00b985b7#32,0x00100713#32,0x00e29863#32]
def ptrL1 : List (BitVec 32) := [0x00b885b7#32,0x00070637#32,0x0a800693#32]
def ptrEnd : List (BitVec 32) := [0x006585b3#32]
def pointersCommon : List (BitVec 32) := ptrPre ++ (ptrMid ++ (ptrL1 ++ ptrEnd))
def storeCommon : List (BitVec 32) := [0xf55ff0ef#32] ++ (pointersCommon ++ [0x1b00006f#32])

def bumpPub : List (BitVec 32) := [0x001f0f13,0x012a3023,0x01e23023]
def digitsDyn : List (BitVec 32) := [0x00001537,0x26050513,0x008a0593,0x00d50633]
def aBodyCore : List (BitVec 32) :=
  bumpPub ++ ([0xff4fc0ef#32] ++ (digitsDyn ++ ([0xfe0fc0ef#32] ++ [0x00018067#32])))
def prepSyn1 : List (BitVec 32) :=
  [0xf20f8813#32,0x0682b503#32,0x00004337#32,0x73130313#32,
   0x03200393#32,0xfa000893#32,0xc18fe0ef#32,0xc19fe06f#32]
def aBody : List (BitVec 32) := aBodyCore ++ prepSyn1

theorem length (l : Fin 3) : (code l).length = 2 := rfl
theorem storeCommon_length : storeCommon.length = 16 := rfl
theorem aBody_length : aBody.length = 18 := rfl

shrincs_block ptrPreB := symRun {} ptrPre 0x1000#64 7
shrincs_block ptrMidB := symRun {} ptrMid 0x1000#64 3
shrincs_block ptrL1B := symRun {} ptrL1 0x1000#64 3
shrincs_block ptrEndB := symRun {} ptrEnd 0x1000#64 1
shrincs_block pub := symRun {} bumpPub 0x1000#64 3
shrincs_block digDyn := symRun {} digitsDyn 0x1000#64 4

structure Args (l : Fin 3) (n tree : Nat) (s : MachineState) : Prop where
  src : s.getReg .x10 = 0x60000
  dst : s.getReg .x11 = w (heap l n)
  stop : s.getReg .x12 = w (0x60000+8*Release.words l)
  dlen : s.getReg .x13 = w (8*htL (l.val+1))
  addr : s.getReg .x20 = w (recordAt l n)
  key : s.getReg .x18 = w tree
  num : s.getReg .x4 = w (count l)
  size : s.getReg .x30 = w n

theorem pointers_common_run (hc : CodeAt im 0x4a28 pointersCommon) (hp : s.pc = 0x4a28)
    (hx5 : s.getReg .x5 = w l.val) (hx4 : s.getReg .x4 = w (count l))
    (key : s.getReg .x18 = w tree) (len : s.getReg .x30 = w n)
    (ptr : s.getReg .x31 = w (recordAt l 0)) (stride : s.getReg .x7 = w 0x21000) :
    ∃ t k, k ≤ 14 ∧ Steps im s k (k+3) t ∧ t.pc = 0x4a60 ∧
      t.getReg .x3 = s.getReg .x3 ∧ Args l n tree t ∧ ∀ q, t.getMem q = s.getMem q := by
  have addr : s.getReg .x30 * s.getReg .x7 + s.getReg .x31 = w (recordAt l n) := by
    rw [len,stride,ptr,w,w,w,w,bv_ofNat_mul,bv_ofNat_add]
    congr 1
    unfold recordAt base SFit.retry; omega
  have dest : w (heap l 0) + s.getReg .x30 * s.getReg .x7 = w (heap l n) := by
    rw [len,stride,w,w,w,w,bv_ofNat_mul,bv_ofNat_add]
    congr 1
    unfold heap base SFit.retry; omega
  obtain ⟨cPre,r⟩ := split_code hc
  change CodeAt im 0x4a44 _ at r
  obtain ⟨cMid,r⟩ := split_code r
  change CodeAt im 0x4a50 _ at r
  obtain ⟨cL1,cEnd⟩ := split_code r
  change CodeAt im 0x4a5c ptrEnd at cEnd
  have sPre := symRun_reloc ptrPreB rfl cPre s hp trivial
  let u0 := ptrPreB.res.st.toState s (ptrPreB.res.pc.eval s + (0x4a28#64 - 0x1000#64))
  fin_cases l
  · have pu0 : u0.pc = 0x4a5c := by
      simp [u0,SymState.toState_pc,ptrPreB.res,E.eval,CmpOp.eval,hx5]
    have sEnd := symRun_reloc ptrEndB rfl cEnd u0 pu0 trivial
    refine ⟨_,8,by decide,sPre.trans sEnd,rfl,rfl,
      ⟨rfl,by simpa [u0,SymState.toState_getReg,ptrEndB.res,ptrPreB.res,RegFile.get,E.eval,BinOp.eval] using (show (0xb80000#64 : Word) + _ = _ from dest),
       rfl,rfl,addr,key,hx4,len⟩,fun _ => rfl⟩
  · have pu0 : u0.pc = 0x4a44 := by
      simp [u0,SymState.toState_pc,ptrPreB.res,E.eval,CmpOp.eval,hx5]
    have sMid := symRun_reloc ptrMidB rfl cMid u0 pu0 trivial
    let u1 := ptrMidB.res.st.toState u0 (ptrMidB.res.pc.eval u0 + (0x4a44#64 - 0x1000#64))
    have pu1 : u1.pc = 0x4a50 := by
      simp [u1,u0,SymState.toState_pc,ptrMidB.res,ptrPreB.res,RegFile.get,E.eval,CmpOp.eval,hx5]
    have sL1 := symRun_reloc ptrL1B rfl cL1 u1 pu1 trivial
    let u2 := ptrL1B.res.st.toState u1 (ptrL1B.res.pc.eval u1 + (0x4a50#64 - 0x1000#64))
    have sEnd := symRun_reloc ptrEndB rfl cEnd u2 rfl trivial
    refine ⟨_,14,by decide,((sPre.trans sMid).trans sL1).trans sEnd,rfl,rfl,
      ⟨rfl,by simpa [u2,u1,u0,SymState.toState_getReg,ptrEndB.res,ptrL1B.res,ptrMidB.res,ptrPreB.res,RegFile.get,E.eval,BinOp.eval] using (show (0xb88000#64 : Word) + _ = _ from dest),
       rfl,rfl,addr,key,hx4,len⟩,fun _ => rfl⟩
  · have pu0 : u0.pc = 0x4a44 := by
      simp [u0,SymState.toState_pc,ptrPreB.res,E.eval,CmpOp.eval,hx5]
      rfl
    have sMid := symRun_reloc ptrMidB rfl cMid u0 pu0 trivial
    let u1 := ptrMidB.res.st.toState u0 (ptrMidB.res.pc.eval u0 + (0x4a44#64 - 0x1000#64))
    have pu1 : u1.pc = 0x4a5c := by
      simp [u1,u0,SymState.toState_pc,ptrMidB.res,ptrPreB.res,RegFile.get,E.eval,CmpOp.eval,hx5]
      rfl
    have sEnd := symRun_reloc ptrEndB rfl cEnd u1 pu1 trivial
    refine ⟨_,11,by decide,(sPre.trans sMid).trans sEnd,rfl,rfl,
      ⟨rfl,by simpa [u1,u0,SymState.toState_getReg,ptrEndB.res,ptrMidB.res,ptrPreB.res,RegFile.get,E.eval,BinOp.eval] using (show (0xb98000#64 : Word) + _ = _ from dest),
       rfl,rfl,addr,key,hx4,len⟩,fun _ => rfl⟩

theorem digits_run (hc : CodeAt im pc digitsDyn) (hp : s.pc = pc)
    (addr : s.getReg .x20 = w (recordAt l n))
    (dlen : s.getReg .x13 = w (8*htL (l.val+1))) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = pc+16 ∧ t.getReg .x10 = 0x1260 ∧
      t.getReg .x11 = w (recordAt l n+8) ∧ t.getReg .x12 = w (0x1260+8*htL (l.val+1)) ∧
      t.getReg .x20 = w (recordAt l n) ∧ t.getReg .x3 = s.getReg .x3 ∧
      ∀ q, t.getMem q = s.getMem q := by
  have dst : s.getReg .x20 + 8#64 = w (recordAt l n+8) := by rw [addr]; exact bv_ofNat_add _ 8
  have stop : s.getReg .x13 + 0x1260#64 = w (0x1260+8*htL (l.val+1)) := by
    rw [BitVec.add_comm,dlen,show (0x1260#64 : Word) = w 0x1260 from rfl,w,w,bv_ofNat_add]
  exact ⟨_,symRun_reloc digDyn rfl hc s hp trivial,bv_reloc_pc0 pc 16,rfl,dst,
    by simpa [SymState.toState_getReg,digDyn.res,RegFile.get,E.eval,BinOp.eval] using stop,addr,rfl,fun _ => rfl⟩

theorem publish_run (hc : CodeAt im pc bumpPub) (hp : s.pc = pc)
    (hi : n < 26) (a : Args l n tree s) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = pc+12 ∧
      t.getReg .x10 = 0x60000 ∧ t.getReg .x11 = w (heap l n) ∧
      t.getReg .x12 = w (0x60000+8*Release.words l) ∧ t.getReg .x13 = w (8*htL (l.val+1)) ∧
      t.getReg .x20 = w (recordAt l n) ∧ t.getReg .x3 = s.getReg .x3 ∧
      cell t (count l) = w (n+1) ∧ cell t (recordAt l n) = w tree ∧
      ∀ q, q ≠ w (count l) → q ≠ w (recordAt l n) → t.getMem q = s.getMem q := by
  have ne : w (recordAt l n) ≠ w (count l) := by
    unfold recordAt base SFit.retry count
    exact Resume.distinct (by omega) (by omega) (by omega)
  have num : s.getReg .x30 + 1#64 = w (n+1) := by rw [a.size]; exact bv_ofNat_add n 1
  refine ⟨_,symRun_reloc pub rfl hc s hp ?_,bv_reloc_pc0 pc 12,
    a.src,a.dst,a.stop,a.dlen,a.addr,rfl,?_,?_,?_⟩
  · simp only [Result.obligs,pub.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,a.addr,a.num,
      BitVec.add_zero]
    unfold count recordAt base SFit.retry
    constructor <;> apply accessValid_of_align8 <;> (try unfold MEMORY_BYTES) <;> omega
  · simp [cell,SymState.toState_getMem,pub.res,memEval,Addr.eval,E.eval,BinOp.eval,a.num,num,w]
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

theorem write_run (headAt : CodeAt im 0x4978 Winner.headSub)
    (scAt : CodeAt im 0x4a24 storeCommon) (ha : CodeAt im 0x4c10 aBody)
    (hcpy : CodeAt im 0x1410 (Release.moveCode ++ [0x00008067#32])) (place : pc = storePC l)
    (hc : CodeAt im pc (code l)) (hp : s.pc = pc)
    (dg : DigMem s gd) (hn : n < 26) (size : cell s (count l) = w n)
    (a : PairAt s 0x60000 (htShape l) win.pair) (ok : WotsOK (l.val+1) win.word)
    (digitsAt : WDigs s win.word (htL (l.val+1))) :
    ∃ t k, k ≤ cost l+30 ∧ Steps im s k (k+3) t ∧ t.pc = pc+8 ∧
      t.getReg .x20 = w (recordAt l n) ∧ MemEqOutside (frame l n) s t ∧
      cell t (count l) = w (n+1) ∧ WinAt t l n (htTree l gd.pos.nat) win := by
  obtain ⟨luiAt,callAt⟩ := split_code hc
  change CodeAt im (pc+4) [storeCall l] at callAt
  obtain ⟨u0,su0,pu0,u0_24,_,m0⟩ := Winner.lui_layer_run luiAt hp
  have decSt : decodeInstruction (storeCall l) = some (.base (.JAL .x3 (storeOff l))) := by
    fin_cases l <;> rfl
  have tgtSt : pc+4 + signExtend21 (storeOff l) = 0x4a24 := by rw [place]; fin_cases l <;> rfl
  have fetchSt : fetch im u0 = some (.base (.JAL .x3 (storeOff l))) :=
    (CodeAt.fetch_at callAt 0 (storeCall l) rfl u0 (pu0.trans (BitVec.add_zero _).symm)).trans decSt
  let u1 := (u0.setReg .x3 (pc+4+4)).setPC 0x4a24
  have jSt : Steps im u0 1 1 u1 := by
    refine Steps.step fetchSt ?_ (Steps.refl _)
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,pu0,u1]
    exact congrArg _ tgtSt
  obtain ⟨callH,rSC⟩ := split_code scAt
  change CodeAt im 0x4a28 _ at rSC
  obtain ⟨ptrAt,jumpA⟩ := split_code rSC
  change CodeAt im 0x4a60 [0x1b00006f#32] at jumpA
  have jH := Steps.of_jal_ra ((CodeAt.fetch_at callH 0 0xf55ff0ef#32 rfl u1 rfl).trans
    (show decodeInstruction 0xf55ff0ef#32 = some (.base (.JAL .x1 0x1fff54)) from rfl))
  rw [show u1.pc = 0x4a24#64 from rfl,show (0x4a24#64 : Word) + signExtend21 0x1fff54 = 0x4978 from rfl] at jH
  let u2 := (u1.setReg .x1 (0x4a24#64+4)).setPC 0x4978
  change Steps im u1 1 1 u2 at jH
  obtain ⟨h0,sh0,ph0,_,h0_3,_,mh0,h0_4,h0_5,h0_18,_,h0_30,h0_31,h0_7⟩ :=
    Winner.head_sub_run headAt rfl (s := u2) (dg := Winner.digest_keep dg (fun q _ _ => m0 q)) u0_24
  have ph0' : h0.pc = 0x4a28 := ph0.trans (by change (0x4a24#64+4) &&& ~~~1#64 = _; rfl)
  have h0_30' : h0.getReg .x30 = w n := h0_30.trans ((m0 _).trans size)
  obtain ⟨p0,kp,hkp,sp0,pp0,p0_3,reg,mp0⟩ :=
    pointers_common_run ptrAt ph0' h0_5 h0_4 h0_18 h0_30' h0_31 h0_7
  have jA := Sr.UO.Retry.jump jumpA 0x1b0 rfl pp0
  let u3 := p0.setPC 0x4c10
  change Steps im p0 1 1 u3 at jA
  have reg3 : Args l n (htTree l gd.pos.nat) u3 :=
    ⟨reg.src,reg.dst,reg.stop,reg.dlen,reg.addr,reg.key,reg.num,reg.size⟩
  have m_pre (q) : u3.getMem q = s.getMem q := (mp0 q).trans ((mh0 q).trans (m0 q))
  have ra3 : u3.getReg .x3 &&& ~~~1#64 = pc+8 := by
    change p0.getReg .x3 &&& ~~~1#64 = pc+8
    rw [p0_3,h0_3]
    change (pc+4+4) &&& ~~~1#64 = pc+8
    rw [place]; fin_cases l <;> rfl
  obtain ⟨aCoreAt,_⟩ := split_code ha
  obtain ⟨pubAt,r⟩ := split_code aCoreAt
  change CodeAt im 0x4c1c _ at r
  obtain ⟨call1At,r⟩ := split_code r
  change CodeAt im 0x4c20 _ at r
  obtain ⟨args,r⟩ := split_code r
  change CodeAt im 0x4c30 _ at r
  obtain ⟨call2At,retAt⟩ := split_code r
  change CodeAt im 0x4c34 [0x00018067#32] at retAt
  obtain ⟨cMove,cRet⟩ := split_code hcpy
  change CodeAt im 0x1424 [0x00008067#32] at cRet
  obtain ⟨u,pu_st,pu,src0,dst0,stop0,dlen0,addr0,ra_u,num,key,mem⟩ :=
    publish_run pubAt rfl hn reg3
  obtain ⟨lo,sep,hi,al,pos,max⟩ := bounds l hn
  have countLo : 0x18040 ≤ count l ∧ count l < 0x18058 := by unfold count; omega
  have keep (d : Nat) (hd : d < 0x10000 ∨ 0x60000 ≤ d ∧ d < 0x70000) :
      cell u d = cell s d :=
    (mem _ (Resume.distinct (by omega) (by omega) (by omega))
      (Resume.distinct (by omega) (by omega) (by omega))).trans (m_pre _)
  have orig : PairAt u 0x60000 (htShape l) win.pair := by
    refine Release.pair (a := 0x60000) (b := 0x60000) (by omega) ?_ a
    have cap : Release.words l ≤ 8192 := by fin_cases l <;> decide
    exact fun k hk => keep _ (by omega)
  have j1 := Steps.of_jal_ra ((CodeAt.fetch_at call1At 0 0xff4fc0ef#32 rfl u
    (pu.trans (show (0x4c10 : Word) + 12 = 0x4c1c by rfl))).trans
    (show decodeInstruction 0xff4fc0ef#32 = some (.base (.JAL .x1 0x1fc7f4)) from rfl))
  rw [pu] at j1
  let uc1 := (u.setReg .x1 0x4c20).setPC 0x1410
  change Steps im u 1 1 uc1 at j1
  have uc1r : RegsPreserved [.x1] u uc1 := fun r hr =>
    MachineState.getReg_setPC.trans (MachineState.getReg_setReg_ne _ _ _ _ (by simpa [eq_comm] using hr))
  have orig1 : PairAt uc1 0x60000 (htShape l) win.pair :=
    Release.pair (s := u) (a := 0x60000) (b := 0x60000) (by omega) (fun _ _ => rfl) orig
  obtain ⟨v0,uv0,pv0,rv0,mv0,pair0⟩ :=
    Release.save_retry (s := uc1) (i := n) (by change n ≤ 25; omega) l.isLt cMove rfl
      ((uc1r .x10 (by decide)).trans src0) ((uc1r .x11 (by decide)).trans dst0)
      ((uc1r .x12 (by decide)).trans stop0) orig1
  have r1 := Steps.of_ret cRet 0 rfl v0 pv0
  have uc1x1 : uc1.getReg .x1 = 0x4c20 :=
    MachineState.getReg_setPC.trans (MachineState.getReg_setReg_eq (by decide))
  have v0x1 : v0.getReg .x1 &&& ~~~1#64 = 0x4c20 := by
    rw [rv0 .x1 (by decide),uc1x1]; rfl
  rw [v0x1] at r1
  let v := v0.setPC 0x4c20
  change Steps im v0 1 1 v at r1
  obtain ⟨z,vz,pz,src,dst,stop,addr,ra_z,mz⟩ :=
    digits_run args (s := v) rfl
      ((rv0 .x20 (by decide)).trans ((uc1r .x20 (by decide)).trans addr0))
      ((rv0 .x13 (by decide)).trans ((uc1r .x13 (by decide)).trans dlen0))
  have j2 := Steps.of_jal_ra ((CodeAt.fetch_at call2At 0 0xfe0fc0ef#32 rfl z
    (pz.trans (show (0x4c20 : Word) + 16 = 0x4c30 by rfl))).trans
    (show decodeInstruction 0xfe0fc0ef#32 = some (.base (.JAL .x1 0x1fc7e0)) from rfl))
  rw [pz] at j2
  let zc2 := (z.setReg .x1 0x4c34).setPC 0x1410
  change Steps im z 1 1 zc2 at j2
  have zc2r : RegsPreserved [.x1] z zc2 := fun r hr =>
    MachineState.getReg_setPC.trans (MachineState.getReg_setReg_ne _ _ _ _ (by simpa [eq_comm] using hr))
  obtain ⟨w00,zt0,pt0,rt0,mt0,cp⟩ := Release.move_run (s := zc2) (a := 0x1260) (n := htL (l.val+1))
    cMove rfl pos ((zc2r .x10 (by decide)).trans src) ((zc2r .x11 (by decide)).trans dst)
    ((zc2r .x12 (by decide)).trans stop) (by decide) (by omega) (.inl (by omega))
    (by unfold MEMORY_BYTES; omega) (by unfold MEMORY_BYTES; omega)
  have r2 := Steps.of_ret cRet 0 rfl w00 pt0
  have zc2x1 : zc2.getReg .x1 = 0x4c34 :=
    MachineState.getReg_setPC.trans (MachineState.getReg_setReg_eq (by decide))
  have w00x1 : w00.getReg .x1 &&& ~~~1#64 = 0x4c34 := by
    rw [rt0 .x1 (by decide),zc2x1]; rfl
  rw [w00x1] at r2
  let w0 := w00.setPC 0x4c34
  change Steps im w00 1 1 w0 at r2
  have fetchRet : fetch im w0 = some (.base (.JALR .x0 .x3 0#12)) :=
    (CodeAt.fetch_at retAt 0 0x00018067#32 rfl w0 rfl).trans rfl
  have ra_w : w0.getReg .x3 &&& ~~~1#64 = pc+8 := by
    change w00.getReg .x3 &&& ~~~1#64 = pc+8
    rw [rt0 .x3 (by decide),zc2r .x3 (by decide),ra_z,
      show v.getReg .x3 = v0.getReg .x3 from rfl,rv0 .x3 (by decide),
      uc1r .x3 (by decide),ra_u]; exact ra3
  have retStep : Steps im w0 1 1 (w0.setPC (pc+8)) := by
    refine Steps.step fetchRet ?_ (Steps.refl _)
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,signExtend12]
    exact congrArg w0.setPC ra_w
  let t := w0.setPC (pc+8)
  have last (d : Nat) (hd : d ≤ recordAt l n) : cell t d = cell v d := by
    refine (mt0 _ ?_).trans (mz _)
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp; omega
  have mid (d : Nat) (hd : d < heap l n ∨ d = recordAt l n) : cell v d = cell u d := by
    apply mv0
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp; omega
  have shape := (wots_cut (by omega) _).mp ok
  have steps := ((((((((((((((su0.trans jSt).trans jH).trans sh0).trans sp0).trans jA).trans pu_st).trans j1).trans uv0).trans r1).trans vz).trans j2).trans zt0).trans r2).trans retStep)
  refine ⟨t,_,by unfold cost; omega,steps.of_eq rfl (by omega),rfl,
    (rt0 .x20 (by decide)).trans ((zc2r .x20 (by decide)).trans addr),?_,
    (last _ (by omega)).trans ((mid _ (by omega)).trans num),⟨?_,
      (last _ le_rfl).trans ((mid _ (.inr rfl)).trans key),?_,shape.1,?_⟩⟩
  · intro q hq
    simp [frame] at hq
    refine (mt0 q (by simp; omega)).trans ((mz q).trans ((mv0 q (by simp; omega)).trans
      ((mem q ?_ ?_).trans (m_pre q))))
    all_goals rintro rfl; rw [show (w _).toNat = _ from bv_ofNat_toNat_of_lt (by omega)] at hq; omega
  · exact lt_of_le_of_lt (Nat.div_le_self _ _) (Short.pos_lt gd.pos)
  · refine Release.pair (s := v0) (a := heap l n) (b := heap l n) (by omega) ?_ pair0
    exact fun k hk => last _ (by omega)
  · intro k hk
    refine ⟨lt_of_lt_of_le (shape.2.1 k hk) (Nat.sub_le _ _),?_⟩
    change cell w00 _ = _
    rw [show recordAt l n + 8*(1+k) = recordAt l n+8+8*k by omega,cp k hk]
    refine (mz _).trans ((mid _ (by omega)).trans ((keep _ (by omega)).trans ?_))
    have dig := digitsAt k hk
    unfold S2795.Machine.Img.ADDR_WOTS_DIGS at dig
    rw [bv_ofNat_add] at dig
    exact dig


def load : List (BitVec 32) := [0x0001a337,0x04033303]
def route (fail : Bool) := load ++ [if fail then 0x00c30067#32 else 0x00030067]
def shared := FreshRows.reread ++ (route false ++ route true)
def stage (l : Fin 3) := FreshRows.driver l ++ code l

theorem lengths (l : Fin 3) : (stage l).length = 13 ∧ shared.length = 21 := by
  rw [stage,List.length_append,FreshRows.driver_length,length]
  exact ⟨rfl,rfl⟩

shrincs_block loadBlock := symRun {} load 0x1000#64 2

def Aligned (pc : Word) :=
  ((pc+44) &&& ~~~1#64) = pc+44 ∧ ((pc+56) &&& ~~~1#64) = pc+56

theorem route_run {entry : Word} (fail : Bool) (hc : CodeAt im entry (route fail))
    (hp : s.pc = entry) (tag : s.getMem 0x1a040 = pc+44) (al : Aligned pc) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = (if fail then pc+56 else pc+44) ∧
      ∀ q, t.getMem q = s.getMem q := by
  obtain ⟨head,go⟩ := split_code hc
  change CodeAt im (entry+8) _ at go
  have pre : ∃ t, Steps im s 2 2 t ∧ t.pc = entry+8 ∧ t.getReg .x6 = pc+44 ∧
      ∀ q, t.getMem q = s.getMem q :=
    ⟨_,symRun_reloc loadBlock rfl head s hp (by simp only [Result.obligs,loadBlock.res,Oblig.all]),
      bv_reloc_pc0 entry 8,tag,fun _ => rfl⟩
  obtain ⟨v,st,pos,r,mem⟩ := pre
  let off := if fail then 12#12 else 0#12
  have fetch : fetch im v = some (.base (.JALR .x0 .x6 off)) :=
    (CodeAt.fetch_at go 0 _ rfl v (by simpa using pos)).trans (by cases fail <;> rfl)
  let toPC := if fail then pc+56 else pc+44
  have step : ordinaryStep v (.base (.JALR .x0 .x6 off)) = some (v.setPC toPC) := by
    cases fail
    · simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,off,
        toPC,r,signExtend12]
      exact congrArg v.setPC al.1
    · have eq : pc+44+12 = pc+56 := BitVec.add_assoc _ _ _
      simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,off,
        toPC,r,signExtend12]
      change v.setPC ((pc+44+12) &&& ~~~1#64) = _
      rw [eq,al.2]; rfl
  exact ⟨_,st.trans (Steps.step fetch step (Steps.refl _)),rfl,mem⟩

variable {p : Parts} {sk : SecretKey} {msg : Message} {top : Scheme.Top}
    {x : BitVec 256} {fuel : Nat} {sharedPC : Word}

structure Linked (p : Parts) (pc sharedPC : Word) (l : Fin 3) : Prop where
  driver : CodeAt p.image pc (FreshRows.driver l)
  store : CodeAt p.image (pc+44) (code l)
  read : CodeAt p.image sharedPC FreshRows.reread
  yes : CodeAt p.image (sharedPC+60) (route false)
  no : CodeAt p.image (sharedPC+72) (route true)
  headAt : CodeAt p.image 0x4978 Winner.headSub
  frontAt : CodeAt p.image 0x49c8 Winner.stageFront
  missAt : CodeAt p.image 0x49f0 FreshRows.stageMiss
  storeCommonAt : CodeAt p.image 0x4a24 storeCommon
  sharedInit : CodeAt p.image 0x4d74 Winner.helpers
  dShared : CodeAt p.image 0x4bec FreshRows.dBody
  aShared : CodeAt p.image 0x4c10 aBody
  entryPlace : pc = Winner.entryPC l
  searchPlace : pc+8 = FreshRows.searchPC l
  storePlace : pc+44 = storePC l
  align : Aligned pc
  winJump : ∃ d, decodeInstruction p.win = some (.base (.JAL .x0 d)) ∧ 0x26d0 + signExtend21 d = sharedPC
  failJump : ∃ d, decodeInstruction p.fail = some (.base (.JAL .x0 d)) ∧ 0x2338 + signExtend21 d = sharedPC+72

theorem linked (headAt : CodeAt p.image 0x4978 Winner.headSub)
    (frontAt : CodeAt p.image 0x49c8 Winner.stageFront)
    (missAt : CodeAt p.image 0x49f0 FreshRows.stageMiss)
    (storeCommonAt : CodeAt p.image 0x4a24 storeCommon)
    (sharedInit : CodeAt p.image 0x4d74 Winner.helpers)
    (dShared : CodeAt p.image 0x4bec FreshRows.dBody) (aShared : CodeAt p.image 0x4c10 aBody)
    (entryPlace : pc = Winner.entryPC l)
    (searchPlace : pc+8 = FreshRows.searchPC l) (storePlace : pc+44 = storePC l)
    (body : CodeAt p.image pc (stage l)) (tail : CodeAt p.image sharedPC shared)
    (win : ∃ d, decodeInstruction p.win = some (.base (.JAL .x0 d)) ∧ 0x26d0 + signExtend21 d = sharedPC)
    (fail : ∃ d, decodeInstruction p.fail = some (.base (.JAL .x0 d)) ∧ 0x2338 + signExtend21 d = sharedPC+72) : Linked p pc sharedPC l := by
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
    · change (pc.toNat+44)%2^64%2 = 0; omega
    · change (pc.toNat+56)%2^64%2 = 0; omega
  exact ⟨driver,store,read,yes,no,headAt,frontAt,missAt,storeCommonAt,sharedInit,dShared,aShared,
    entryPlace,searchPlace,storePlace,al,win,fail⟩

theorem fail_at (fit : p.Fits) : CodeAt p.image 0x2338 [p.fail] := by
  have bound : 1816+p.tail.length < 2^32 := by
    have := fit.limit
    unfold MAX_PROGRAM_BYTES at this
    rw [p.length]; omega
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
  | none => t.pc = pc+56 ∧ Resume.Pending t j cache
  | some (win,active,next) =>
    t.pc = pc+52 ∧ Resume.Pending t j next ∧ (∀ k < l.val, (wins k next.wins).length ≤ j) ∧
    (∃ i < 26, t.getReg .x20 = w (recordAt l i) ∧ WinAt t l i (htTree l gd.pos.nat) win) ∧
    Fold91.Trace.Recorded (layer l) (gd.pos.leafAt l) active t

def storeSteps (l : Fin 3) : Nat := ![20650,41130,20650] l
def budget (l : Fin 3) := FreshRows.treeBudget l + 16 + storeSteps l

structure Finished (p : Parts) (pc : Word) (l : Fin 3) (gd : GoodDigest) (sk : SecretKey)
    (msg : Message) (top : Scheme.Top) (x : BitVec 256) (fuel i j : Nat) (cache : PrefixCache)
    (s t : MachineState) (y : Answer) (c : ExecCost) : Prop where
  cycles : c.cycles ≤ SFit.fresh l + Sr.UO.Retry.Lower.price (layer l) - 100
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
    (tag : s.getMem 0x1a040 = pc+44) :
    ∃ t, Steps p.image s 4 4 t ∧ t.pc = pc+56 ∧ ∀ q, t.getMem q = s.getMem q := by
  obtain ⟨d,dec,dst⟩ := hc.failJump
  have jump := Sr.UO.Retry.jump (fail_at fit) d dec hp
  rw [dst] at jump
  obtain ⟨v,st,pos,mem⟩ := route_run (s := s.setPC (sharedPC+72)) true hc.no rfl tag hc.align
  exact ⟨_,jump.trans st,pos,mem⟩

theorem yes_run (hc : Linked p pc sharedPC l)
    (hcpy : CodeAt p.image 0x1410 (Release.moveCode ++ [0x00008067#32]))
    (hp : s.pc = sharedPC+60) (tag : s.getMem 0x1a040 = pc+44)
    (dg : DigMem s gd) (hn : n < 26) (size : cell s (count l) = w n)
    (a : PairAt s 0x60000 (htShape l) win.pair) (ok : WotsOK (l.val+1) win.word)
    (digitsAt : WDigs s win.word (htL (l.val+1))) :
    ∃ t k, k ≤ cost l+30 ∧ Steps p.image s (3+k) (3+(k+3)) t ∧ t.pc = pc+52 ∧
      t.getReg .x20 = w (recordAt l n) ∧ MemEqOutside (frame l n) s t ∧
      cell t (count l) = w (n+1) ∧ WinAt t l n (htTree l gd.pos.nat) win := by
  obtain ⟨v,st,pos,m⟩ := route_run false hc.yes hp tag hc.align
  have pair : PairAt v 0x60000 (htShape l) win.pair :=
    Release.pair (a := 0x60000) (b := 0x60000) (by omega) (fun _ _ => m _) a
  obtain ⟨u,k,hk,last,endAt,addr,mem,num,h⟩ := write_run hc.headAt hc.storeCommonAt hc.aShared hcpy
    hc.storePlace hc.store pos (Winner.digest_keep dg (fun q _ _ => m q)) hn ((m _).trans size)
    pair ok (fun k hk => (m _).trans (digitsAt k hk))
  exact ⟨_,k,hk,st.trans last,endAt.trans (BitVec.add_assoc pc 44 8),addr,
    fun q hq => (mem q hq).trans (m q),num,h⟩

theorem stage_cost (l : Fin 3) :
    cost l + 33 ≤ storeSteps l ∧ cost l + 136 ≤ 104371 ∧ SFit.hit l ≤ SFit.fresh l ∧
      100 ≤ Sr.UO.Retry.Lower.price (layer l) := by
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
    (tag : s.getMem 0x1a040 = pc+44) (sv : Resume.Saved p s sk msg top x fuel i j gd.pos)
    (a : Ready s j l cache) (q : FreshRows.Queried l gd cr (sharedPC+60) s t y c)
    (ok : ∀ pair ans, y.top = some (pair,ans) →
      WotsOK (l.val+1) ((decodeHWotsTarget (l.val+1) cr ans).getD [])) :
    ∃ k cyc u, k ≤ storeSteps l ∧ Steps p.image t k cyc u ∧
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
    refine ⟨4,4,_,by fin_cases l <;> decide,st,?_,?_,checkpoint.keep fit (fun q _ => mem q),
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
    obtain ⟨u,kw,hkw,st,pu,addr,mem,num,h⟩ := yes_run (win := win) hc p.memcpySub_at pos ptr q.digest hn
      (r.1.prefixAt.win l l.isLt).2.1 atPair (ok pair ans eq) digs
    obtain ⟨next,lower⟩ := commit r cap rfl mem num h
    obtain ⟨sv',dg',act'⟩ := after_write fit hn mem checkpoint q.digest q.saved
    obtain ⟨bk,bc,_,_⟩ := stage_cost l
    refine ⟨_,_,_,by omega,st,?_,?_,sv',dg',pu,next,lower,⟨n,hn,addr,h⟩,act'⟩
    · simp only [ExecCost.add]; omega
    · intro d hd
      simp only [effects,List.forall_mem_append] at hd
      exact (mem d hd.2).trans (q.frame d hd.1.1)

theorem cached_finish {y : Answer} {c : ExecCost}
    (fit : p.Fits)
    (sv : Resume.Saved p s sk msg top x fuel i j gd.pos)
    (dg : DigMem s gd) (a : Ready s j l cache)
    (q : Winner.Hit pc s t l (htTree l gd.pos.nat) (gd.pos.leafAt l) win cache y c) :
    Finished p pc l gd sk msg top x fuel i j cache s t y c := by
  obtain ⟨pos,⟨_,cy,mem⟩,⟨k,hk,ptr,winner⟩,⟨act,rfl,active⟩,_⟩ := q
  have ne : l.val ≠ 3 := by omega
  have := FreshRows.slab_room l
  have keep : MemEqOutside (SFit.treeFrame l true) s t := mem
  have pref := a.1.prefixAt.keep (t := t) (by
    intro d hd
    apply keep
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp [SFit.treeFrame,ne]; omega)
  refine ⟨?_,?_,sv.keep fit ?_,Winner.digest_keep dg ?_,pos,
    ⟨pref,a.1.one,a.1.zero⟩,fun d hd => a.2 d (by omega),⟨k,hk,ptr,winner⟩,active⟩
  · have ⟨_,_,h1,h2⟩ := stage_cost l
    change c.cycles ≤ SFit.hit l at cy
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

theorem signTree_run (fit : p.Fits) (hc : Linked p pc sharedPC l) (cap : j ≤ REJ_CAP)
    (hp : s.pc = Starts.pc (layer l)) (h30 : s.getReg .x30 = pc)
    (base : s.getReg .x3 = w (dataBase p.runtime))
    (tr : s.getReg .x18 = w (htTree l gd.pos.nat)) (tag : s.getMem 0x1a040 = pc+44)
    (sv : Resume.Saved p s sk msg top x fuel i j gd.pos) (dg : DigMem s gd)
    (a : Ready s j l cache) (up : Node)
    (carry : s.getMem 0x1a038 = w (auth0Strip (l.val+1) up).2) :
    SimRun p.image s (signTreeS (againU fullUP) (skSeedOf sk) gd.pos l up cache)
      (budget l) (Finished p pc l gd sk msg top x fuel i j cache s) := by
  cases hit : cache.wins.lookup (l.val,htTree l gd.pos.nat) with
  | some win =>
    have call := Winner.cached_run hc.headAt hc.frontAt hc.sharedInit hc.entryPlace fit
      (FreshRows.driver_at hc.driver).1 hp h30 sv.inp base tr dg a.1.prefixAt hit up
    refine call.conseq ?_ (fun t y c q _ => cached_finish fit sv dg a q)
    have := (stage_cost l).2.2.1
    unfold budget FreshRows.treeBudget; omega
  | none =>
    obtain ⟨off,jump,target⟩ := hc.winJump
    have lt : 0 < htCarryT (l.val+1) := by fin_cases l <;> decide
    have call := FreshRows.again_run hc.headAt hc.frontAt hc.missAt hc.sharedInit hc.dShared
      hc.entryPlace hc.searchPlace hc.read off jump target fit hc.driver hp h30 sv.inp
      base tr dg a.1.prefixAt hit carry (Nat.mod_lt _ lt)
    rw [miss_eq (l := l) _ _ hit]
    refine SimRun.then_steps_var ((call.inv (valid _ _ _ _ _ _ _ l.isLt)).map _) ?_
    rintro t _ c ⟨y,⟨q,ok⟩,rfl⟩ _
    exact fresh_finish fit hc cap tag sv a q ok

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Store
