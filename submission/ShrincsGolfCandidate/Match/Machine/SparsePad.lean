-- Modified 2026-12-21 (Yukon, S5: unified Row/Winner/FreshRows/Store/Carry loop at 0x47ac..0x4ac4; signer 21648 -> 20876 bytes; ours)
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
      accU (skipOK (l + 1)) (l + 1) cr a = true) (pairedTreeU fullUP seed l tree opn tr lf cr) :=
  (Out.all _).bind fun _ _ => (full_acc _ _ _ _).bind fun _ h => h

theorem acc_word {l cr : Nat} {a : BitVec 256} (hl : l < 4) (h : accU (skipOK l) l cr a = true) : WotsOK l ((decodeHWotsTarget l cr a).getD []) := by
  change (decodeHWotsTarget l cr a).any (skipOK l) = true at h
  cases e : decodeHWotsTarget l cr a with
  | none => rw [e] at h; cases h
  | some ds => exact target_ok hl e


theorem valid (seed : BitVec 128) (l tree opn tr lf cr : Nat) (hl : l < 3) :
    PathInv (fun r => ∀ q a, r.top = some (q,a) →
      WotsOK (l+1) ((decodeHWotsTarget (l+1) cr a).getD []))
      (pairedTreeU (againU fullUP) seed l tree opn tr lf cr) := by
  rw [FreshRows.tree_again]
  refine (treeU_inv seed l tree opn tr lf cr).bind ?_
  intro r h
  unfold FreshRows.askTop
  split
  · exact fun q a e => acc_word (by omega) (h q a e)
  · exact (Out.all _).bind fun _ _ q a e => acc_word (by omega) (h q a e)

variable {im : Image} {pc : Word} {s t : MachineState} {gd : PairedVerify.Item}
    {cache : PrefixCache} {l : Fin 3} {j i n tree : Nat} {win : Selected}

def count (l : Nat) := 0x18040 + 8*l

def ptrHead : List (BitVec 32) :=
  [0x027f0333#32, 0x01f30a33#32, 0x00b805b7#32, 0x00068637#32, 0x0b000693#32, 0x00028e63#32]
def ptrMid : List (BitVec 32) := [0x00b985b7#32, 0x00200393#32, 0x00728863#32]
def ptrOdd : List (BitVec 32) := [0x00b885b7#32, 0x00070637#32, 0x0a800693#32]
def pubCode : List (BitVec 32) :=
  [0x006585b3#32, 0x00060537#32, 0x001f0f13#32, 0x012a3023#32, 0x05e23023#32]
def digitsA : List (BitVec 32) := [0x00001537#32, 0x26050513#32, 0x008a0593#32, 0x00d50633#32]
def writeCode : List (BitVec 32) :=
  [0xf09ffe6f#32] ++ (ptrHead ++ (ptrMid ++ (ptrOdd ++ (pubCode ++
    ([0xe7dff0ef#32] ++ (digitsA ++ ([0xe69ff0ef#32] ++ [0xe35ff06f#32])))))))

def miss0 : List (BitVec 32) := [0x0001a337#32, 0x04033283#32, 0xd20282e3#32]
def miss1 : List (BitVec 32) := [0x00100313#32, 0xd2628ce3#32]
def miss2 : List (BitVec 32) := [0xd4dff06f#32]
def missCode : List (BitVec 32) := miss0 ++ (miss1 ++ miss2)

def copyCode : List (BitVec 32) := Release.moveCode ++ [0x00008067#32]
def shared : List (BitVec 32) := FreshRows.reread ++ [0xebdfd06f#32]
def dispCode : List (BitVec 32) := [0x000012b7#32, 0x00550463#32, 0x1890106f#32, 0xcb9fe06f#32]
shrincs_block dispPreBlk := symRun {} (dispCode.take 2) 0x2f84#64 2

theorem writeCode_length : writeCode.length = 25 := rfl
theorem missCode_length : missCode.length = 6 := rfl
theorem copyCode_length : copyCode.length = 6 := rfl
theorem shared_length : shared.length = 16 := rfl

shrincs_block ptrHeadBlk := symRun {} ptrHead 0x4918#64 6
shrincs_block ptrMidBlk := symRun {} ptrMid 0x4930#64 3
shrincs_block ptrOddBlk := symRun {} ptrOdd 0x493c#64 3
shrincs_block pubBlk := symRun {} pubCode 0x4948#64 5
shrincs_block digA := symRun {} digitsA 0x4960#64 4
shrincs_block miss0Blk := symRun {} miss0 0x4978#64 3
shrincs_block miss1Blk := symRun {} miss1 0x4984#64 2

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

theorem digitsA_run (hc : CodeAt im 0x4960 digitsA) (hp : s.pc = 0x4960)
    (addr : s.getReg .x20 = w (recordAt l n)) (len : s.getReg .x13 = w (8*htL (l.val+1))) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = 0x4970 ∧ t.getReg .x10 = 0x1260 ∧
      t.getReg .x11 = w (recordAt l n+8) ∧ t.getReg .x12 = w (0x1260+8*htL (l.val+1)) ∧
      t.getReg .x20 = w (recordAt l n) ∧ RegsPreserved [.x10,.x11,.x12] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  have dst : s.getReg .x20 + 8#64 = w (recordAt l n+8) := by rw [addr]; exact bv_ofNat_add _ 8
  refine ⟨_,symRun_sound digA hc s hp trivial,rfl,rfl,dst,?_,addr,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  simp only [Result.toState_getReg,digA.res,RegFile.get,E.eval,BinOp.eval,len,w,BitVec.add_comm]
  exact bv_ofNat_add _ _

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
  replace cap : j ≤ 25 := cap.trans (by decide)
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

def cost (l : Nat) := 51 + 5*Release.words l + 5*htL (l+1)

theorem write_run (hls : CodeAt im 0x47f0 Winner.loadLShift) (hh : CodeAt im 0x481c Winner.loadHdr)
    (hw : CodeAt im 0x4914 writeCode) (hcp : CodeAt im 0x47d8 copyCode)
    (hp : s.pc = 0x4914) (tag : s.getMem 0x1a040 = w l.val)
    (dg : Mid.DigMem s gd) (hn : n < 26) (size : cell s (count l) = w n)
    (a : PairAt s 0x60000 (htShape l) win.pair) (ok : WotsOK (l.val+1) win.word)
    (digitsAt : WDigs s win.word (htL (l.val+1))) :
    ∃ t k c, k ≤ cost l ∧ c ≤ cost l + 3 ∧ Steps im s k c t ∧ t.pc = 0x47a8 ∧
      t.getReg .x20 = w (recordAt l n) ∧ MemEqOutside (frame l n) s t ∧
      cell t (count l) = w (n+1) ∧ WinAt t l n (htTree l gd.pos.nat) win := by
  have hc0 : CodeAt im 0x4914 [0xf09ffe6f#32] := CodeAt.sub hw 0 1 (by decide)
  have hph : CodeAt im 0x4918 ptrHead := CodeAt.sub hw 1 6 (by decide)
  have hpm : CodeAt im 0x4930 ptrMid := CodeAt.sub hw 7 3 (by decide)
  have hpo : CodeAt im 0x493c ptrOdd := CodeAt.sub hw 10 3 (by decide)
  have hpub : CodeAt im 0x4948 pubCode := CodeAt.sub hw 13 5 (by decide)
  have hcc1 : CodeAt im 0x495c [0xe7dff0ef#32] := CodeAt.sub hw 18 1 (by decide)
  have hdig : CodeAt im 0x4960 digitsA := CodeAt.sub hw 19 4 (by decide)
  have hcc2 : CodeAt im 0x4970 [0xe69ff0ef#32] := CodeAt.sub hw 23 1 (by decide)
  have hjlp : CodeAt im 0x4974 [0xe35ff06f#32] := CodeAt.sub hw 24 1 (by decide)
  obtain ⟨hmove, hret⟩ := split_code hcp
  change CodeAt im 0x47ec [0x00008067#32] at hret
  have fj0 : fetch im s = some (.base (.JAL .x28 0x1fff08#21)) :=
    (CodeAt.fetch_at hc0 0 0xf09ffe6f#32 rfl s (hp.trans (BitVec.add_zero _).symm)).trans rfl
  let u0 := (s.setReg .x28 (s.pc + 4#64)).setPC (s.pc + signExtend21 0x1fff08#21)
  have s0 : Steps im s 1 1 u0 :=
    Steps.step fj0 (by simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,u0]) (Steps.refl _)
  have p0 : u0.pc = 0x481c := by change s.pc + signExtend21 0x1fff08#21 = _; rw [hp]; rfl
  have t3_0 : u0.getReg .x28 &&& ~~~1#64 = 0x4918 := by
    have : u0.getReg .x28 = s.pc + 4#64 := by simp [u0,MachineState.getReg,MachineState.setReg,MachineState.setPC]
    rw [this,hp]; rfl
  have dg0 : Mid.DigMem u0 gd := ⟨dg.pos,dg.leaf,dg.own0,dg.uLog,dg.leaves,dg.owners,dg.words⟩
  obtain ⟨v0,sv0,pv0,_,mv0,v0_4,v0_5,v0_7,v0_18,_,v0_30,v0_31⟩ := Winner.loadHdr_run hls hh p0 tag dg0
  rw [t3_0] at pv0
  have v0_30' : v0.getReg .x30 = w n := v0_30.trans size
  have sh := symRun_sound ptrHeadBlk hph v0 pv0 trivial
  set v1 := ptrHeadBlk.res.toState v0 with hv1
  have r1 : RegsPreserved [.x6,.x11,.x12,.x13,.x20] v0 v1 := SymState.regsPreserved rfl v0 _
  have m1 : ∀ q, v1.getMem q = v0.getMem q := SymState.memEq_of_nil rfl v0 _
  have v1_6 : v1.getReg .x6 = w (n * 0x21000) := by
    simp only [hv1,Result.toState_getReg,ptrHeadBlk.res,RegFile.get,E.eval,BinOp.eval,v0_30',v0_7]
    exact bv_ofNat_mul n 0x21000
  have v1_20 : v1.getReg .x20 = w (recordAt l n) := by
    simp only [hv1,Result.toState_getReg,ptrHeadBlk.res,RegFile.get,E.eval,BinOp.eval,v0_30',v0_7,v0_31]
    rw [w,w,w,w,bv_ofNat_mul,bv_ofNat_add]; congr 1; unfold recordAt base SFit.retry; omega
  have v1_4 : v1.getReg .x4 = w (0x18000 + 8 * l.val) := (r1 .x4 (by decide)).trans v0_4
  have v1_5 : v1.getReg .x5 = w l.val := (r1 .x5 (by decide)).trans v0_5
  have v1_18 : v1.getReg .x18 = w (htTree l gd.pos.nat) := (r1 .x18 (by decide)).trans v0_18
  have v1_30 : v1.getReg .x30 = w n := (r1 .x30 (by decide)).trans v0_30'
  have ptr_done : ∃ a ka, ka ≤ 12 ∧ Steps im v0 ka (ka+3) a ∧ a.pc = 0x4948 ∧
      a.getReg .x4 = w (0x18000 + 8 * l.val) ∧ a.getReg .x6 = w (n * 0x21000) ∧
      a.getReg .x11 = w (heap l 0) ∧ a.getReg .x12 = w (0x60000 + 8 * Release.words l) ∧
      a.getReg .x13 = w (8 * htL (l.val+1)) ∧ a.getReg .x18 = w (htTree l gd.pos.nat) ∧
      a.getReg .x20 = w (recordAt l n) ∧ a.getReg .x30 = w n ∧
      ∀ q, a.getMem q = v0.getMem q := by
    fin_cases l
    · have p1 : v1.pc = 0x4948 := by
        simp only [hv1,Result.toState_pc,ptrHeadBlk.res,E.eval,CmpOp.eval,v0_5]; decide
      exact ⟨v1,6,by decide,sh,p1,v1_4,v1_6,rfl,rfl,rfl,v1_18,v1_20,v1_30,m1⟩
    · have p1 : v1.pc = 0x4930 := by
        simp only [hv1,Result.toState_pc,ptrHeadBlk.res,E.eval,CmpOp.eval,v0_5]; decide
      have sm := symRun_sound ptrMidBlk hpm v1 p1 trivial
      set v2 := ptrMidBlk.res.toState v1 with hv2
      have r2 : RegsPreserved [.x7,.x11] v1 v2 := SymState.regsPreserved rfl v1 _
      have m2 : ∀ q, v2.getMem q = v1.getMem q := SymState.memEq_of_nil rfl v1 _
      have p2 : v2.pc = 0x493c := by
        simp only [hv2,Result.toState_pc,ptrMidBlk.res,E.eval,CmpOp.eval,v1_5]; decide
      have so := symRun_sound ptrOddBlk hpo v2 p2 trivial
      set v3 := ptrOddBlk.res.toState v2 with hv3
      have r3 : RegsPreserved [.x11,.x12,.x13] v2 v3 := SymState.regsPreserved rfl v2 _
      have m3 : ∀ q, v3.getMem q = v2.getMem q := SymState.memEq_of_nil rfl v2 _
      exact ⟨v3,12,by decide,(sh.trans sm).trans so,rfl,
        (r3 .x4 (by decide)).trans ((r2 .x4 (by decide)).trans v1_4),
        (r3 .x6 (by decide)).trans ((r2 .x6 (by decide)).trans v1_6),
        rfl,rfl,rfl,
        (r3 .x18 (by decide)).trans ((r2 .x18 (by decide)).trans v1_18),
        (r3 .x20 (by decide)).trans ((r2 .x20 (by decide)).trans v1_20),
        (r3 .x30 (by decide)).trans ((r2 .x30 (by decide)).trans v1_30),
        fun q => (m3 q).trans ((m2 q).trans (m1 q))⟩
    · have p1 : v1.pc = 0x4930 := by
        simp only [hv1,Result.toState_pc,ptrHeadBlk.res,E.eval,CmpOp.eval,v0_5]; decide
      have sm := symRun_sound ptrMidBlk hpm v1 p1 trivial
      set v2 := ptrMidBlk.res.toState v1 with hv2
      have r2 : RegsPreserved [.x7,.x11] v1 v2 := SymState.regsPreserved rfl v1 _
      have m2 : ∀ q, v2.getMem q = v1.getMem q := SymState.memEq_of_nil rfl v1 _
      have p2 : v2.pc = 0x4948 := by
        simp only [hv2,Result.toState_pc,ptrMidBlk.res,E.eval,CmpOp.eval,v1_5]; decide
      exact ⟨v2,9,by decide,sh.trans sm,p2,
        (r2 .x4 (by decide)).trans v1_4,(r2 .x6 (by decide)).trans v1_6,
        rfl,
        (r2 .x12 (by decide)).trans (rfl : v1.getReg .x12 = w (0x60000 + 8 * Release.words 2)),
        (r2 .x13 (by decide)).trans (rfl : v1.getReg .x13 = w (8 * htL 3)),
        (r2 .x18 (by decide)).trans v1_18,(r2 .x20 (by decide)).trans v1_20,
        (r2 .x30 (by decide)).trans v1_30,fun q => (m2 q).trans (m1 q)⟩
  obtain ⟨a0,ka,hka,sa0,pa0,a4,a6,a11,a12,a13,a18,a20,a30,ma0⟩ := ptr_done
  have hob : pubBlk.res.obligs a0 := by
    simp only [Result.obligs,pubBlk.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,a20,a4,BitVec.add_zero]
    constructor
    · rw [show w (0x18000 + 8 * l.val) + 64#64 = w (count l) by
        unfold count w; rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add]; congr 1; omega]
      unfold count; apply accessValid_of_align8 <;> (try unfold MEMORY_BYTES) <;> omega
    · unfold recordAt base SFit.retry; apply accessValid_of_align8 <;> (try unfold MEMORY_BYTES) <;> omega
  have spub := symRun_sound pubBlk hpub a0 pa0 hob
  set u := pubBlk.res.toState a0 with hu
  have ru : RegsPreserved [.x10,.x11,.x30] a0 u := SymState.regsPreserved rfl a0 _
  have pu : u.pc = 0x495c := rfl
  have a4_off : a0.getReg .x4 + 64#64 = w (count l) := by
    rw [a4]; unfold count w; rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add]; congr 1; omega
  have ne : w (recordAt l n) ≠ w (count l) := by
    unfold recordAt base SFit.retry count
    exact Resume.distinct (by omega) (by omega) (by omega)
  have num : cell u (count l) = w (n+1) := by
    simp [cell,hu,Result.toState_getMem,pubBlk.res,memEval,Addr.eval,E.eval,BinOp.eval,a4_off,a30,bv_ofNat_add]
  have key : cell u (recordAt l n) = w (htTree l gd.pos.nat) := by
    simp [cell,hu,Result.toState_getMem,pubBlk.res,memEval,Addr.eval,E.eval,a4_off,a20,a18,ne]
  have mem : ∀ q, q ≠ w (count l) → q ≠ w (recordAt l n) → u.getMem q = s.getMem q := by
    intro q h1 h2
    have hm : u.getMem q = a0.getMem q := by
      simp [hu,Result.toState_getMem,pubBlk.res,memEval,Addr.eval,E.eval,a4_off,a20,h1,h2]
    exact hm.trans ((ma0 q).trans (mv0 q))
  have u10 : u.getReg .x10 = 0x60000 := rfl
  have u11 : u.getReg .x11 = w (heap l n) := by
    simp only [hu,Result.toState_getReg,pubBlk.res,RegFile.get,E.eval,BinOp.eval,a11,a6,w,bv_ofNat_add]
    congr 1; unfold heap base SFit.retry; omega
  have u12 : u.getReg .x12 = w (0x60000 + 8 * Release.words l) := (ru .x12 (by decide)).trans a12
  have u13 : u.getReg .x13 = w (8 * htL (l.val+1)) := (ru .x13 (by decide)).trans a13
  have u20 : u.getReg .x20 = w (recordAt l n) := (ru .x20 (by decide)).trans a20
  obtain ⟨lo,sep,hi,al,pos,max⟩ := bounds l hn
  have countLo : 0x18040 ≤ count l ∧ count l < 0x18058 := by unfold count; omega
  have keep (d : Nat) (hd : d < 0x10000 ∨ 0x60000 ≤ d ∧ d < 0x70000) :
      cell u d = cell s d := mem _ (Resume.distinct (by omega) (by omega) (by omega))
        (Resume.distinct (by omega) (by omega) (by omega))
  have orig : PairAt u 0x60000 (htShape l) win.pair := by
    refine Release.pair (a := 0x60000) (b := 0x60000) (by omega) ?_ a
    have cap : Release.words l ≤ 8192 := by fin_cases l <;> decide
    exact fun k hk => keep _ (by omega)
  have fj1 : fetch im u = some (.base (.JAL .x1 0x1ffe7c#21)) :=
    (CodeAt.fetch_at hcc1 0 0xe7dff0ef#32 rfl u (pu.trans (BitVec.add_zero _).symm)).trans rfl
  have sj1 := Steps.of_jal_ra fj1
  set u1 := (u.setReg .x1 (u.pc + 4#64)).setPC (u.pc + signExtend21 0x1ffe7c#21) with hu1
  have pu1 : u1.pc = 0x47d8 := by rw [hu1]; change u.pc + signExtend21 0x1ffe7c#21 = _; rw [pu]; rfl
  have ra1 : u1.getReg .x1 &&& ~~~1#64 = 0x4960 := by rw [hu1,jal_getReg_x1,pu]; rfl
  have orig1 : PairAt u1 0x60000 (htShape l) win.pair :=
    Release.pair (s := u) (a := 0x60000) (b := 0x60000) (by omega) (fun _ _ => rfl) orig
  obtain ⟨v,uv,pv,rv,mv,pair⟩ := Release.save_retry (i := n) (by change n ≤ 25; omega) l.isLt
    hmove pu1 ((jal_getReg_ne _ _ _ (by decide)).trans u10)
    ((jal_getReg_ne _ _ _ (by decide)).trans u11) ((jal_getReg_ne _ _ _ (by decide)).trans u12) orig1
  have sret1 := Steps.of_ret hret 0 rfl v pv
  rw [rv .x1 (by decide),ra1] at sret1
  set v' := v.setPC 0x4960 with hv'
  obtain ⟨z,vz,pz,src,dst,stop,addr,rz,mz⟩ :=
    digitsA_run (s := v') hdig rfl
      ((rv .x20 (by decide)).trans ((jal_getReg_ne _ _ _ (by decide)).trans u20))
      ((rv .x13 (by decide)).trans ((jal_getReg_ne _ _ _ (by decide)).trans u13))
  have fj2 : fetch im z = some (.base (.JAL .x1 0x1ffe68#21)) :=
    (CodeAt.fetch_at hcc2 0 0xe69ff0ef#32 rfl z (pz.trans (BitVec.add_zero _).symm)).trans rfl
  have sj2 := Steps.of_jal_ra fj2
  set z1 := (z.setReg .x1 (z.pc + 4#64)).setPC (z.pc + signExtend21 0x1ffe68#21) with hz1
  have pz1 : z1.pc = 0x47d8 := by rw [hz1]; change z.pc + signExtend21 0x1ffe68#21 = _; rw [pz]; rfl
  have ra2 : z1.getReg .x1 &&& ~~~1#64 = 0x4974 := by rw [hz1,jal_getReg_x1,pz]; rfl
  obtain ⟨t0,zt,pt0,rt,mt,cp⟩ := Release.move_run (a := 0x1260) (n := htL (l.val+1))
    hmove pz1 pos ((jal_getReg_ne _ _ _ (by decide)).trans src)
    ((jal_getReg_ne _ _ _ (by decide)).trans dst) ((jal_getReg_ne _ _ _ (by decide)).trans stop)
    (by decide) (by omega) (.inl (by omega))
    (by unfold MEMORY_BYTES; omega) (by unfold MEMORY_BYTES; omega)
  have sret2 := Steps.of_ret hret 0 rfl t0 pt0
  rw [rt .x1 (by decide),ra2] at sret2
  set t1 := t0.setPC 0x4974 with ht1
  have sjlp := Sr.UO.Retry.jump hjlp 0x1ffe34#21 rfl (rfl : t1.pc = 0x4974)
  rw [show (0x4974 : Word) + signExtend21 0x1ffe34#21 = 0x47a8 by decide] at sjlp
  set t := t1.setPC 0x47a8 with ht
  have pt : t.pc = 0x47a8 := rfl
  have last (d : Nat) (hd : d ≤ recordAt l n) : cell t d = cell v d := by
    refine (mt _ ?_).trans (mz _)
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp; omega
  have mid (d : Nat) (hd : d < heap l n ∨ d = recordAt l n) : cell v d = cell u d := by
    apply mv
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp; omega
  have shape := (wots_cut (by omega) _).mp ok
  have allSteps := (((((((((s0.trans sv0).trans sa0).trans spub).trans sj1).trans uv).trans sret1).trans vz).trans sj2).trans zt).trans (sret2.trans sjlp)
  refine ⟨t,_,_,by unfold cost; simp only [pubBlk.res]; omega,by unfold cost; simp only [pubBlk.res]; omega,allSteps,pt,
    (rt .x20 (by decide)).trans ((jal_getReg_ne _ _ _ (by decide)).trans addr),?_,
    (last _ (by omega)).trans ((mid _ (by omega)).trans num),
    ⟨?_,(last _ le_rfl).trans ((mid _ (.inr rfl)).trans key),?_,shape.1,?_⟩⟩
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
    change cell t0 _ = _
    rw [show recordAt l n + 8*(1+k) = recordAt l n+8+8*k by omega,cp k hk]
    refine (mz _).trans ((mid _ (by omega)).trans ((keep _ (by omega)).trans ?_))
    have dig := digitsAt k hk
    unfold S2795.Machine.Img.ADDR_WOTS_DIGS at dig
    rw [bv_ofNat_add] at dig
    exact dig

theorem miss_run (hc : CodeAt im 0x4978 missCode) (hp : s.pc = 0x4978)
    (tag : s.getMem 0x1a040 = w l.val) :
    ∃ t k, k ≤ 6 ∧ Steps im s k k t ∧ t.pc = Resume.exitPC 0x432c (l.val+1) ∧
      ∀ q, t.getMem q = s.getMem q := by
  have h0 : CodeAt im 0x4978 miss0 := CodeAt.sub hc 0 3 (by decide)
  have h1 : CodeAt im 0x4984 miss1 := CodeAt.sub hc 3 2 (by decide)
  have h2 : CodeAt im 0x498c miss2 := CodeAt.sub hc 5 1 (by decide)
  have tag' : s.getMem 0x1a040#64 = w l.val := tag
  have s0 := symRun_sound miss0Blk h0 s hp (by simp only [Result.obligs,miss0Blk.res,Oblig.all])
  set v0 := miss0Blk.res.toState s with hv0
  have m0 : ∀ q, v0.getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
  have v0_5 : v0.getReg .x5 = w l.val := by
    simp only [hv0,Result.toState_getReg,miss0Blk.res,RegFile.get,E.eval,tag']
  fin_cases l
  · have p0 : v0.pc = Resume.exitPC 0x432c 1 := by
      simp only [hv0,Result.toState_pc,miss0Blk.res,E.eval,CmpOp.eval,tag']; decide
    exact ⟨v0,3,by decide,s0,p0,m0⟩
  · have p0 : v0.pc = 0x4984 := by
      simp only [hv0,Result.toState_pc,miss0Blk.res,E.eval,CmpOp.eval,tag']; decide
    have s1 := symRun_sound miss1Blk h1 v0 p0 trivial
    set v1 := miss1Blk.res.toState v0 with hv1
    have m1 : ∀ q, v1.getMem q = v0.getMem q := SymState.memEq_of_nil rfl v0 _
    have p1 : v1.pc = Resume.exitPC 0x432c 2 := by
      simp only [hv1,Result.toState_pc,miss1Blk.res,E.eval,CmpOp.eval,v0_5]; decide
    exact ⟨v1,5,by decide,s0.trans s1,p1,fun q => (m1 q).trans (m0 q)⟩
  · have p0 : v0.pc = 0x4984 := by
      simp only [hv0,Result.toState_pc,miss0Blk.res,E.eval,CmpOp.eval,tag']; decide
    have s1 := symRun_sound miss1Blk h1 v0 p0 trivial
    set v1 := miss1Blk.res.toState v0 with hv1
    have m1 : ∀ q, v1.getMem q = v0.getMem q := SymState.memEq_of_nil rfl v0 _
    have p1 : v1.pc = 0x498c := by
      simp only [hv1,Result.toState_pc,miss1Blk.res,E.eval,CmpOp.eval,v0_5]; decide
    have s2 := Sr.UO.Retry.jump h2 0x1ffd4c#21 rfl p1
    rw [show (0x498c : Word) + signExtend21 0x1ffd4c#21 = Resume.exitPC 0x432c 3 by decide] at s2
    exact ⟨_,6,by decide,(s0.trans s1).trans s2,rfl,fun q => (m1 q).trans (m0 q)⟩

variable {p : Parts} {sk : SecretKey} {msg : Message} {top : Scheme.Top}
    {x : BitVec 256} {fuel : Nat}

structure Linked (p : Parts) : Prop where
  winner : Winner.At p.image
  fresh : CodeAt p.image 0x4874 FreshRows.freshCode
  search : CodeAt p.image 0x48ac FreshRows.searchCode
  write : CodeAt p.image 0x4914 writeCode
  miss : CodeAt p.image 0x4978 missCode
  shared : CodeAt p.image 0x508c shared
  copy : CodeAt p.image 0x47d8 copyCode
  winJump : ∃ d, decodeInstruction p.win = some (.base (.JAL .x0 d)) ∧ 0x26d0 + signExtend21 d = 0x508c
  failJump : ∃ d, decodeInstruction p.fail = some (.base (.JAL .x0 d)) ∧ 0x2338 + signExtend21 d = 0x4978
  startJump : ∀ l : Fin 3, ∃ d, decodeInstruction (p.exit l) = some (.base (.JAL .x0 d)) ∧
    Starts.pc (layer l) 56 + signExtend21 d = 0x484c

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
    pairedTreeS (againU fullUP) seed pos l up cache =
      choose pos l (auth0Strip (l.val+1) up).2 cache <$>
        pairedTreeU (againU fullUP) seed l (htTree l pos.nat) (pos.leafAt l)
          (htTree (l.val+1) pos.nat) (pos.leafAt (l.val+1)) (auth0Strip (l.val+1) up).2 := by
  simp only [pairedTreeS,miss,map_eq_bind_pure_comp]
  refine bind_congr fun t => ?_
  simp only [Function.comp,choose]
  rcases t.top with _ | ⟨q,a⟩ <;> rfl

def effects (l : Fin 3) (cache : PrefixCache) :=
  FreshRows.workFrame l ++ [(0x3c000,0x3c210)] ++ frame l (wins l cache.wins).length

def result (l : Fin 3) (gd : PairedVerify.Item) (j : Nat) (cache : PrefixCache)
    (t : MachineState) : Answer → Prop
  | none => t.pc = Resume.exitPC 0x432c (l.val+1) ∧ Resume.Pending t j cache
  | some (win,active,next) =>
    t.pc = 0x47a8 ∧ t.getMem 0x1a040 = w l.val ∧
    Resume.Pending t j next ∧ (∀ k < l.val, (wins k next.wins).length ≤ j) ∧
    (∃ i < 26, t.getReg .x20 = w (recordAt l i) ∧ WinAt t l i (htTree l gd.pos.nat) win) ∧
    Fold91.Trace.Recorded (layer l) (gd.pos.leafAt l) active t

def budget (l : Fin 3) := FreshRows.treeBudget l + 16 + 41200

structure Finished (p : Parts) (l : Fin 3) (gd : PairedVerify.Item) (sk : SecretKey)
    (msg : Message) (top : Scheme.Top) (x : BitVec 256) (fuel i j : Nat) (cache : PrefixCache)
    (s t : MachineState) (y : Answer) (c : ExecCost) : Prop where
  cycles : c.cycles ≤ SFit.fresh l + Sr.UO.Retry.Lower.price (layer l)
  frame : MemEqOutside (effects l cache) s t
  checkpoint : Resume.Saved p t sk msg top x fuel i j gd.pos
  digest : Mid.DigMem t gd
  out : result l gd j cache t y

theorem work_keep (fit : p.Fits) (mem : MemEqOutside (FreshRows.workFrame l) s t)
    (sv : Resume.Saved p s sk msg top x fuel i j gd.pos) (a : Ready s j l cache) :
    Resume.Saved p t sk msg top x fuel i j gd.pos ∧ Ready t j l cache := by
  obtain ⟨keep,pref⟩ := FreshRows.tree_keep (gd := gd) fit mem sv a.1.prefixAt
  exact ⟨keep,⟨pref,a.1.one,a.1.zero⟩,a.2⟩

theorem failure (fit : p.Fits) (hc : Linked p) (hp : s.pc = 0x2338)
    (tag : s.getMem 0x1a040 = w l.val) :
    ∃ t k, k ≤ 7 ∧ Steps p.image s k k t ∧ t.pc = Resume.exitPC 0x432c (l.val+1) ∧
      ∀ q, t.getMem q = s.getMem q := by
  obtain ⟨d,dec,dst⟩ := hc.failJump
  have jump := Sr.UO.Retry.jump (fail_at fit) d dec hp
  rw [dst] at jump
  obtain ⟨v,k,hk,st,pos,mem⟩ := miss_run hc.miss (s := s.setPC 0x4978) rfl tag
  exact ⟨v,1+k,by omega,jump.trans st,pos,mem⟩

theorem yes_run (fit : p.Fits) (hc : Linked p)
    (hp : s.pc = 0x50c8) (x10 : s.getReg .x10 = 0x4900) (tag : s.getMem 0x1a040 = w l.val)
    (dg : Mid.DigMem s gd) (hn : n < 26) (size : cell s (count l) = w n)
    (a : PairAt s 0x60000 (htShape l) win.pair) (ok : WotsOK (l.val+1) win.word)
    (digitsAt : WDigs s win.word (htL (l.val+1))) :
    ∃ t k c, k ≤ cost l + 4 ∧ c ≤ cost l + 7 ∧ Steps p.image s k c t ∧ t.pc = 0x47a8 ∧
      t.getReg .x20 = w (recordAt l n) ∧ MemEqOutside (frame l n) s t ∧
      cell t (count l) = w (n+1) ∧ WinAt t l n (htTree l gd.pos.nat) win := by
  have hj : CodeAt p.image 0x50c8 [0xebdfd06f#32] := CodeAt.sub hc.shared 15 1 (by decide)
  have step1 := Sr.UO.Retry.jump hj 0x1fdebc#21 rfl hp
  rw [show (0x50c8 : Word) + signExtend21 0x1fdebc#21 = 0x2f84 by decide] at step1
  let v1 := s.setPC 0x2f84
  have hdisp : CodeAt p.image 0x2f84 dispCode := CodeAt.sub (p.cash_at fit) 270 4 (by decide)
  have hpre : CodeAt p.image 0x2f84 (dispCode.take 2) := CodeAt.sub hdisp 0 2 (by decide)
  have hj2 : CodeAt p.image 0x2f8c [0x1890106f#32] := CodeAt.sub hdisp 2 1 (by decide)
  have step2 := symRun_sound dispPreBlk hpre v1 rfl trivial
  set v2 := dispPreBlk.res.toState v1 with hv2
  have pv2 : v2.pc = 0x2f8c := by
    simp only [hv2, Result.toState_pc, dispPreBlk.res, E.eval, CmpOp.eval,
      show v1.getReg .x10 = 0x4900 from x10]; decide
  have mv2 : ∀ q, v2.getMem q = s.getMem q := SymState.memEq_of_nil rfl v1 _
  have step3 := Sr.UO.Retry.jump hj2 0x001988#21 rfl pv2
  rw [show (0x2f8c : Word) + signExtend21 0x001988#21 = 0x4914 by decide] at step3
  let v := v2.setPC 0x4914
  have mv : ∀ q, v.getMem q = s.getMem q := mv2
  have pair : PairAt v 0x60000 (htShape l) win.pair :=
    Release.pair (s := s) (a := 0x60000) (b := 0x60000) (by omega) (fun _ _ => mv _) a
  obtain ⟨u,kw,cw,hkw,hcw,last,endAt,addr,mem,num,h⟩ := write_run hc.winner.lshift hc.winner.hdr
    hc.write hc.copy (s := v) rfl ((mv _).trans tag) (Winner.digest_keep dg (fun _ _ _ => mv _)) hn
    ((mv _).trans size) pair ok (fun k hk => (mv _).trans (digitsAt k hk))
  exact ⟨u,4+kw,4+cw,by omega,by omega,((step1.trans step2).trans step3).trans last,endAt,addr,
    fun q hq => (mem q hq).trans (mv q),num,h⟩

theorem stage_cost (l : Fin 3) : cost l + 7 ≤ 41200 ∧ SFit.hit l + 1 ≤ SFit.fresh l := by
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
    (sv : Resume.Saved p s sk msg top x fuel i j gd.pos) (dg : Mid.DigMem s gd)
    (saved : Fold91.Trace.Recorded (layer l) (gd.pos.leafAt l) active s) :
    Resume.Saved p t sk msg top x fuel i j gd.pos ∧ Mid.DigMem t gd ∧
      Fold91.Trace.Recorded (layer l) (gd.pos.leafAt l) active t := by
  obtain ⟨lo,sep,hi,_⟩ := bounds l hn
  have := FreshRows.slab_room l
  refine ⟨sv.keep fit ?_,Winner.digest_keep dg ?_,FreshRows.recorded_keep ?_ saved⟩
  all_goals try unfold Resume.Preserve
  all_goals intros; apply mem; simp [frame,count]; omega


theorem fresh_finish {cr : Nat} {y : TreeU} {c : ExecCost}
    (fit : p.Fits) (hc : Linked p) (cap : j ≤ REJ_CAP)
    (tag : s.getMem 0x1a040 = w l.val) (sv : Resume.Saved p s sk msg top x fuel i j gd.pos)
    (a : Ready s j l cache) (q : FreshRows.Queried l gd cr 0x50c8 s t y c)
    (ok : ∀ pair ans, y.top = some (pair,ans) →
      WotsOK (l.val+1) ((decodeHWotsTarget (l.val+1) cr ans).getD [])) :
    ∃ k cyc u, k ≤ 41200 ∧ Steps p.image t k cyc u ∧
      Finished p l gd sk msg top x fuel i j cache s u (choose gd.pos l cr cache y)
        (c.add ⟨k,cyc,0,0⟩) := by
  obtain ⟨checkpoint,r⟩ := work_keep (gd := gd) fit q.frame sv a
  have ptr := (tag_keep q.frame).trans tag
  have out := q.out
  have costBound := q.cycles
  unfold choose
  cases eq : y.top with
  | none =>
    rw [eq] at out
    obtain ⟨u,kf,hkf,st,pos,mem⟩ := failure fit hc out.1 ptr
    have old := r.1
    refine ⟨kf,kf,u,by omega,st,?_,?_,checkpoint.keep fit (fun q _ => mem q),
      Winner.digest_keep q.digest (fun q _ _ => mem q),pos,
      old.prefixAt.keep (fun _ _ => mem _),old.one,old.zero⟩
    · simp only [ExecCost.add]; omega
    · intro d hd
      simp only [effects,List.forall_mem_append] at hd
      exact (mem d).trans (q.frame d hd.1.1)
  | some z =>
    rcases z with ⟨pair,ans⟩
    rw [eq] at out
    obtain ⟨pos,x10,atPair,digs⟩ := out
    let win : Selected := ⟨pair,(decodeHWotsTarget (l.val+1) cr ans).getD []⟩
    let n := (wins l cache.wins).length
    have hn : n < 26 := by
      have bound : n ≤ j := r.2 _ le_rfl
      replace cap : j ≤ 25 := cap.trans (by decide)
      omega
    obtain ⟨u,kw,cw,hkw,hcw,st,pu,addr,mem,num,h⟩ := yes_run (win := win) fit hc pos x10 ptr q.digest hn
      (r.1.prefixAt.win l l.isLt).2.1 atPair (ok pair ans eq) digs
    obtain ⟨next,lower⟩ := commit r cap rfl mem num h
    obtain ⟨sv',dg',act'⟩ := after_write fit hn mem checkpoint q.digest q.saved
    have bill := (stage_cost l).1
    have tagu : u.getMem 0x1a040 = w l.val := by
      obtain ⟨lo,sep,hi,_⟩ := bounds l hn
      refine (mem _ ?_).trans ptr
      simp [frame,count]; omega
    refine ⟨kw,cw,u,by omega,st,?_,?_,sv',dg',pu,tagu,next,lower,⟨n,hn,addr,h⟩,act'⟩
    · simp only [ExecCost.add]; omega
    · intro d hd
      simp only [effects,List.forall_mem_append] at hd
      exact (mem d hd.2).trans (q.frame d hd.1.1)

theorem cached_finish {y : Answer} {c : ExecCost}
    (fit : p.Fits) (hc : Linked p)
    (tag : s.getMem 0x1a040 = w l.val)
    (sv : Resume.Saved p s sk msg top x fuel i j gd.pos)
    (dg : Mid.DigMem s gd) (a : Ready s j l cache)
    (q : Winner.Hit s t l (htTree l gd.pos.nat) (gd.pos.leafAt l) win cache y c) :
    ∃ u, Steps p.image t 1 1 u ∧
      Finished p l gd sk msg top x fuel i j cache s u y (c.add ⟨1,1,0,0⟩) := by
  obtain ⟨pos,⟨_,cy,mem⟩,⟨k,hk,ptr,winner⟩,⟨act,rfl,active⟩,_⟩ := q
  have branch : CodeAt p.image 0x4870 [0xf39ff06f#32] := CodeAt.sub hc.winner.stage 9 1 (by decide)
  have step := Sr.UO.Retry.jump branch 0x1fff38#21 rfl pos
  rw [show (0x4870 : Word) + signExtend21 0x1fff38#21 = 0x47a8 by decide] at step
  have ne : l.val ≠ 3 := by omega
  have := FreshRows.slab_room l
  let u := t.setPC 0x47a8
  have keep : MemEqOutside (SFit.treeFrame l true) s u := mem
  have pref := a.1.prefixAt.keep (t := u) (by
    intro d hd
    apply keep
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp [SFit.treeFrame,ne]; omega)
  have tagu : u.getMem 0x1a040 = w l.val := (keep _ (by simp [SFit.treeFrame,ne]; omega)).trans tag
  refine ⟨u,step,?_,?_,sv.keep fit ?_,Winner.digest_keep dg ?_,rfl,tagu,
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
  · exact ⟨winner.bound,winner.key,
      Release.pair (a := heap l k) (b := heap l k) (s := t) (by omega) (fun _ _ => rfl) winner.pair,
      winner.size,winner.digit⟩
  · exact FreshRows.recorded_keep (s := t) (fun _ _ _ => rfl) active

theorem signTree_run (fit : p.Fits) (hc : Linked p) (cap : j ≤ REJ_CAP)
    (hp : s.pc = Starts.pc (layer l) ∧ s.getReg .x2 = 0xfa0000) (base : s.getReg .x3 = w (dataBase p.runtime))
    (tr : s.getReg .x18 = w (htTree l gd.pos.nat)) (tag : s.getMem 0x1a040 = w l.val)
    (sv : Resume.Saved p s sk msg top x fuel i j gd.pos) (dg : Mid.DigMem s gd)
    (a : Ready s j l cache) (up : Node)
    (carry : s.getMem 0x1a038 = w (auth0Strip (l.val+1) up).2) :
    SimRun p.image s (pairedTreeS (againU fullUP) (skSeedOf sk) gd.pos l up cache)
      (budget l) (Finished p l gd sk msg top x fuel i j cache s) := by
  obtain ⟨d,dec,dst⟩ := hc.startJump l
  cases hit : cache.wins.lookup (l.val,htTree l gd.pos.nat) with
  | some win =>
    have call := Winner.cached_run hc.winner fit d dec dst hp tag sv.inp base tr dg a.1.prefixAt hit up
    refine (SimRun.then_steps_var (M := 1)
      (Q := Finished p l gd sk msg top x fuel i j cache s) call ?_).conseq ?_
      (fun _ _ _ h _ => h)
    · intro t y c q _
      obtain ⟨u,step,h⟩ := cached_finish fit hc tag sv dg a q
      exact ⟨1,1,_,le_rfl,step,h⟩
    · have := (stage_cost l).2
      unfold budget FreshRows.treeBudget; omega
  | none =>
    obtain ⟨off,jump,target⟩ := hc.winJump
    have lt : 0 < htCarryT (l.val+1) := by fin_cases l <;> decide
    have read : CodeAt p.image 0x508c FreshRows.reread := CodeAt.sub hc.shared 0 15 (by decide)
    have call := FreshRows.again_run hc.winner hc.fresh hc.search read off jump target fit d dec dst hp tag sv.inp
      base tr dg a.1.prefixAt hit carry (Nat.mod_lt _ lt)
    rw [miss_eq (l := l) _ _ hit]
    refine SimRun.then_steps_var ((call.inv (valid _ _ _ _ _ _ _ l.isLt)).map _) ?_
    rintro t _ c ⟨y,⟨q,ok⟩,rfl⟩ _
    exact fresh_finish fit hc cap tag sv a q ok

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Store
