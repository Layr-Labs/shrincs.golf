-- Modified 2026-12-19 (Yukon, K18 L1: the walk lemmas take `WalkW` (pop and put as properties; x1 = ra threaded where sp is; a put may take `xp` <= 2 more steps); idea: RKursatV, submission 979dcf0d (change 18))
-- Modified 2026-12-19 (Yukon, R-s: the top search's program copy jumps to the shared one; the paths head moves into its words; idea: Yukon K5): `HandlersB` (handlers with a budget parameter), `ms_core_gen` and `top_entry_gen` (any prefix that reaches the clear).
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.SrLazyEnd
import ShrincsGolfCandidate.Match.Machine.SrBatchAll
import ShrincsGolfCandidate.Match.Machine.SrTopMain
import ShrincsGolfCandidate.Match.Machine.SrSum
import ShrincsGolfCandidate.Match.Machine.WotsDpRows
import ShrincsGolfCandidate.Match.BudHard
import ShrincsGolfCandidate.Match.Machine.ImgKeygen

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Packed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2769.Scheme

variable {d : WalkPlan} {s : MachineState} {ends : List (List Node)}

structure StagedEnds (d : WalkPlan) (s : MachineState) (ends : List (List Node)) : Prop where
  size : ∀ lf < d.width, (ends.getD lf []).length = 3
  mem : ∀ lf < d.width, ∀ j < 3, NodeAt s (BitVec.ofNat 64 (0xd4000+72*lf+24*j))
    ((ends.getD lf []).getD j 0)

structure LinearRows (d : WalkPlan) (s : MachineState) : Prop where
  slots : ∀ i, 2 ≤ i → i < 2*d.width →
    (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr i))) 0).toNat = d.capacity i ∧
    (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr i+8))) 0).toNat = d.entry i
  tip : ∀ i, d.width ≤ i → i < 2*d.width →
    let lf := TopE.physical d.layer i
    d.capacity i = mNonce d.layer ∧
    s.getMem (BitVec.ofNat 64 (stateAddr i+16)) = BitVec.ofNat 64 (256+d.layer.val*4096+lf*65536) ∧
    s.getMem (BitVec.ofNat 64 (stateAddr i+40)) = BitVec.ofNat 64 (0xd4000+72*lf)
  join : ∀ i, 1 ≤ i → i < d.width →
    d.capacity i = TopE.limit d.layer i.log2 i ∧ d.modulus i = TopE.modulus d.layer i.log2 i ∧
    RowAt s (stateAddr i) (d.modulus i) (d.bucket i) ∧
    s.getMem (BitVec.ofNat 64 (stateAddr i+40)) = 0 ∧
    (i ≠ 1 → s.getMem (BitVec.ofNat 64 (stateAddr i+16)) =
      BitVec.ofNat 64 (512+d.layer.val*4096+(i-2^i.log2)*65536+(htHeight d.layer-i.log2-1)*2^28))

theorem LinearRows.rows (a : LinearRows d s) (e : StagedEnds d s ends) :
    ∀ (t : Tr) (p x : Nat), x < 2^p → TopE.Chk d.layer t p (2^p+x) = true →
      Rows d s ends t (2^p+x) (htHeight d.layer-p) x
  | .tip n, p, x, hx, h => by
    have hl := d.layer.isLt
    simp only [TopE.Chk, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq,
      TopE.searchTips, if_pos hl, min_eq_left hl.le] at h
    obtain ⟨⟨lo,hi⟩,cap⟩ := h
    obtain ⟨_,lf,bound⟩ := TopE.leaf_route hl hx lo hi
    rw [(TopE.ht_rows _ hl).1] at lo hi
    obtain ⟨n',hd,ptr⟩ := a.tip _ lo hi
    simp only [Rows,lf]
    exact ⟨lo,hi,n'.trans cap.symm,bound,hd,ptr,e.size _ bound,e.mem _ bound⟩
  | .join m n l r, p, x, hx, h => by
    have hl := d.layer.isLt
    simp only [TopE.Chk, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, TopE.searchTips,
      if_pos hl, (TopE.ht_rows _ hl).1] at h
    obtain ⟨⟨⟨⟨⟨hi,cap⟩,mod⟩,_⟩,left⟩,right⟩ := h
    have lo : 1 ≤ 2^p+x := by have := Nat.two_pow_pos p; omega
    obtain ⟨cn,bm,row,z,hd⟩ := a.join _ lo hi
    rw [TopE.lg hx] at cn bm hd
    rw [show 2^p+x-2^p = x by omega] at hd
    have eq := bm.trans mod
    rw [eq] at row
    refine ⟨lo,hi,cn.trans cap.symm,eq,row,z,hd,?_,?_⟩
    · have two : 2^(p+1)+2*x = 2*(2^p+x) := by rw [pow_succ]; omega
      rw [← two,Nat.sub_sub]
      exact LinearRows.rows a e l (p+1) _ (by rw [pow_succ]; omega) (by rwa [two])
    · have two : 2^(p+1)+(2*x+1) = 2*(2^p+x)+1 := by rw [pow_succ]; omega
      rw [← two,Nat.sub_sub]
      exact LinearRows.rows a e r (p+1) _ (by rw [pow_succ]; omega) (by rwa [two])

theorem LinearRows.descriptors (a : LinearRows d s) (e : StagedEnds d s ends) :
    d.Descriptors s ends := by
  have hl := d.layer.isLt
  have ok := TopE.chk_tab d.layer (by omega)
  rw [Wk.tabTr,if_pos hl] at ok
  exact ⟨a.rows e _ 0 0 (by decide) ok,a.slots⟩

end ShrincsGolfCandidate.S2769.Machine.Sr.Packed
namespace ShrincsGolfCandidate.S2769.Machine.Sr.Packed.Setup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2769.Scheme
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
structure Band where
  lo : Nat
  hi : Nat
  ent : Nat
  buf : Nat
  deriving Inhabited
def cuts : Nat → List Nat
  | 1 => [2,4,8,16,32,64,128,248,256,496,512,992,1024,1984]
  | 3 => [2,4,8,16,32,64,103,128,206,256,412,512,824]
  | _ => [2,4,8,16,32,64,128,256,512,1024]
def base : Nat → Nat
  | 0 => 0xad3320 | 1 => 0xb0ef60 | 2 => 0xad9bc0 | _ => 0x98ec00
def cap (k i : Nat) := TopE.limit k i.log2 i
def md (k i : Nat) := TopE.modulus k i.log2 i
def head (k i : Nat) :=
  if htN k ≤ i then 256+k*4096+TopE.physical k i*65536 else
  if i = 1 then 516 else 512+k*4096+(i-2^i.log2)*65536+(htHeight k-i.log2-1)*2^28
def ptr (k i : Nat) := if htN k ≤ i then 0xd4000 + 72*TopE.physical k i else 0
def es (k i : Nat) := if i = 1 then 0 else (if htN k ≤ i then 24 else if k = 3 then 48 else 40) * cap k i
def bs (k i : Nat) := (if i = 1 then (if k = 3 then 8 else 16) else if k = 3 then 32 else 16) * md k i
def ds (k i : Nat) := if htN k ≤ i then 72 else 0
def Band.e (g : Band) (k i : Nat) := g.ent + (i-g.lo)*es k g.lo
def Band.b (g : Band) (k i : Nat) := g.buf + (i-g.lo)*bs k g.lo
def build (k : Nat) : List Nat → Nat → Nat → Nat → List Band
  | [], _, _, _ => []
  | z::zs, i, e, b =>
    let g : Band := ⟨i,z,e,b⟩
    g :: build k zs z (g.e k z) (g.b k z)
def bands (k : Nat) := build k (cuts k) 1 0x700000 (base k)
def seek (i : Nat) : List Band → Band
  | [] => default
  | g::gs => if i < g.hi then g else seek i gs
def plan (l : Fin 4) (tree : Nat) : WalkPlan :=
  ⟨⟨fun i => (seek i (bands l)).e l i,fun i => (seek i (bands l)).b l i,cap l,md l⟩,l,tree⟩
def flat (k a z : Nat) : Prop :=
  a.log2 = z.log2 ∧ (a = 1 → z = 1) ∧ (htN k ≤ z → htN k ≤ a) ∧
  (2^htHeight k ≤ z → 2^htHeight k ≤ a) ∧
  (htHeight k-a.log2 = 2 → htDeep k ≤ 4*(z-2^a.log2) → htDeep k ≤ 4*(a-2^a.log2)) ∧
  (htHeight k-a.log2 = 3 → htDeep k ≤ 8*(z-2^a.log2) → htDeep k ≤ 8*(a-2^a.log2))
instance (k a z : Nat) : Decidable (flat k a z) := by unfold flat; infer_instance
def Good (k : Nat) (g : Band) : Prop :=
  1 ≤ g.lo ∧ g.lo < g.hi ∧ g.hi ≤ 2*htN k ∧ flat k g.lo (g.hi-1) ∧
  g.ent%8 = 0 ∧ g.buf%8 = 0 ∧ 0x700000 ≤ g.ent ∧ g.e k g.hi ≤ base k ∧
  g.b k g.hi ≤ (if k = 3 then 0xdad2a0 else 0xb80000) ∧
  cap k g.lo < 2^32 ∧ (2 ≤ g.lo → 0 < cap k g.lo ∧ cap k g.lo < 65535) ∧
  md k g.lo ≤ 2^20 ∧ (g.lo < htN k → 0 < md k g.lo)
instance (k : Nat) (g : Band) : Decidable (Good k g) := by unfold Good; infer_instance
def check (k : Nat) : List Band → Nat → Nat → Nat → Bool
  | [], i, _, _ => i == 2*htN k
  | g::gs, i, e, b => decide (Good k g) && g.lo == i && g.ent == e && g.buf == b &&
    check k gs g.hi (g.e k g.hi) (g.b k g.hi)
theorem checked (k : Nat) (hk : k < 4) :
    check k (bands k) 1 0x700000 (base k) = true ∧ (bands k).length ≤ 14 ∧
    base k < 2^24 ∧ 1 < htN k ∧ htN k ≤ 992 := by
  interval_cases k <;> exact ⟨rfl,by decide,by decide,by decide,by decide⟩
section
variable {k i j tree : Nat} {g : Band} {l : Fin 4}
theorem Good.same (h : Good k g) (hk : k < 4) (a : g.lo ≤ i) (z : i < g.hi) :
    cap k i = cap k g.lo ∧ md k i = md k g.lo ∧
    head k i = head k g.lo + (i-g.lo)*65536 ∧ ptr k i = ptr k g.lo + (i-g.lo)*ds k g.lo := by
  obtain ⟨pos,_,_,⟨lg,one,w,r,s,t⟩,_⟩ := h
  have lg' : i.log2 = g.lo.log2 := by
    apply (Nat.log2_eq_iff (by omega : i ≠ 0)).2
    have u := (Nat.log2_eq_iff (by omega : g.hi-1 ≠ 0)).1 lg.symm
    have := Nat.log2_self_le (show g.lo ≠ 0 by omega)
    omega
  have pw := Nat.log2_self_le (show g.lo ≠ 0 by omega)
  have w' : htN k ≤ i ↔ htN k ≤ g.lo := by omega
  have w'' : i < 2^htHeight k ↔ g.lo < 2^htHeight k := by omega
  have st : TopE.shortJoin k g.lo.log2 i = TopE.shortJoin k g.lo.log2 g.lo := by
    simp only [TopE.shortJoin]
    by_cases q : htHeight k-g.lo.log2 = 2
    · have eq : htDeep k ≤ 4*(i-2^g.lo.log2) ↔ htDeep k ≤ 4*(g.lo-2^g.lo.log2) := by omega
      simp only [eq]
    · rw [show (htHeight k-g.lo.log2 == 2) = false by simp [q]]; rfl
  have sp : htHeight k-g.lo.log2 = 3 ∧ htDeep k ≤ 8*(i-2^g.lo.log2) ↔
      htHeight k-g.lo.log2 = 3 ∧ htDeep k ≤ 8*(g.lo-2^g.lo.log2) := by omega
  have eq : i = 1 ↔ g.lo = 1 := by omega
  simp only [cap,md,head,ptr,ds,TopE.limit,TopE.modulus,TopE.physical,
    (TopE.ht_rows _ hk).1,lg',st,w',w'',sp,eq,true_and]
  split_ifs <;> omega
end
section
variable {k i a e b : Nat} {xs : List Band} {l : Fin 4} {tree : Nat}
theorem first (h : check k xs a e b = true) (ha : a < 2*htN k) :
    (seek a xs).e k a = e ∧ (seek a xs).b k a = b := by
  cases xs with
  | nil => simp [check] at h; omega
  | cons g gs =>
    simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hg,rfl⟩,rfl⟩,rfl⟩,_⟩ := h
    simp [seek,hg.2.1,Band.e,Band.b]
theorem locate (h : check k xs a e b = true) (ha : a ≤ i) (hi : i < 2*htN k) :
    let g := seek i xs
    Good k g ∧ g.lo ≤ i ∧ i < g.hi ∧
    (i+1 < 2*htN k → (seek (i+1) xs).e k (i+1) = g.e k (i+1) ∧
      (seek (i+1) xs).b k (i+1) = g.b k (i+1)) := by
  induction xs generalizing a e b with
  | nil => simp [check] at h; omega
  | cons g gs ih =>
    simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hg,rfl⟩,_⟩,_⟩,tail⟩ := h
    by_cases inG : i < g.hi
    · rw [seek,if_pos inG]
      refine ⟨hg,ha,inG,fun he => ?_⟩
      rw [seek]
      split
      · exact ⟨rfl,rfl⟩
      · rw [show i+1 = g.hi by omega] at he ⊢
        exact first tail he
    · rw [seek,if_neg inG,seek,if_neg (by omega)]
      exact ih tail (by omega)
theorem plan_valid (l : Fin 4) (tree : Nat) : (plan l tree).Valid := by
  obtain ⟨hc,_,_,w,_⟩ := checked _ l.isLt
  have b1 := (first hc (by omega)).2
  constructor
  · intro i il ih
    change i < 2*htN l at ih
    let g := seek i (bands l)
    obtain ⟨hg,a,z,next⟩ := locate hc (by omega : 1 ≤ i) ih
    change Good l g at hg
    change g.lo ≤ i at a
    change i < g.hi at z
    have eq := (hg.same l.isLt a z).1
    obtain ⟨pos,_,_,⟨_,root,_⟩,al,_,lo,hi,_,_,size,_⟩ := hg
    have nr : g.lo ≠ 1 := by omega
    specialize size (by omega)
    have step : 24*cap l g.lo ≤ es l g.lo ∧ es l g.lo%8 = 0 := by
      unfold es; rw [if_neg nr]; split_ifs <;> omega
    have inc : g.e l (i+1) = g.e l i + es l g.lo := by
      unfold Band.e
      rw [show i+1-g.lo = i-g.lo+1 by omega,Nat.succ_mul,Nat.add_assoc]
    have last : g.e l (i+1) ≤ g.e l g.hi :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    change g.e l i%8 = 0 ∧ 0x700000 ≤ g.e l i ∧ 0 < cap l i ∧ cap l i < 65535 ∧
      g.e l i + 24*cap l i ≤ if i = 2*htN l-1 then (seek 1 (bands l)).b l 1
        else (seek (i+1) (bands l)).e l (i+1)
    rw [eq,b1]
    refine ⟨?_,by unfold Band.e; omega,size.1,size.2,?_⟩
    · simp [Band.e,Nat.add_mod,Nat.mul_mod,step.2,al]
    · split
      · omega
      · rw [(next (by omega)).1]; change _ ≤ g.e l (i+1); omega
  · intro i il ih
    change i < htN l at ih
    let g := seek i (bands l)
    obtain ⟨hg,a,z,next⟩ := locate hc il (by omega)
    change Good l g at hg
    change g.lo ≤ i at a
    change i < g.hi at z
    have eq := (hg.same l.isLt a z).2.1
    obtain ⟨_,_,_,_,_,al,_,_,hi,_,_,sm,nz⟩ := hg
    have step : 8*md l g.lo ≤ bs l g.lo ∧ bs l g.lo%8 = 0 := by
      unfold bs; split_ifs <;> omega
    have inc : g.b l (i+1) = g.b l i + bs l g.lo := by
      unfold Band.b
      rw [show i+1-g.lo = i-g.lo+1 by omega,Nat.succ_mul,Nat.add_assoc]
    have last : g.b l (i+1) ≤ g.b l g.hi :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    change g.b l i%8 = 0 ∧ 0 < md l i ∧ md l i ≤ 2^20 ∧
      g.b l i + 8*md l i ≤ if i = htN l-1 then (if l.val = 3 then 0xdad2a0 else 0xb80000)
        else (seek (i+1) (bands l)).b l (i+1)
    rw [eq]
    refine ⟨?_,nz (by omega),sm,?_⟩
    · simp [Band.b,Nat.add_mod,Nat.mul_mod,step.2,al]
    · split
      · omega
      · rw [(next (by omega)).2]; change _ ≤ g.b l (i+1); omega
end
section
abbrev W := BitVec.ofNat 64
def pair (x y : Nat) := W (x+2^32*y)
def radix (m : Nat) := if m = 0 then 0 else 2^64 % m
def code : List (BitVec 32) := [
  0x0001b683#32,0x0081b703#32,0x0101b783#32,0x0181b803#32,
  0x0201b883#32,0x0281b903#32,0x0301b983#32,0x0381ba03#32,
  0x00d4b023#32,0x00e4b423#32,0x00f4b823#32,0x0004bc23#32,
  0x0204b023#32,0x0304b423#32,0x0314b823#32,0x04048493#32,
  0x01270733#32,0x005787b3#32,0x01380833#32,0xfffa0a13#32,
  0xfc0a18e3#32,0x04018193#32,0xfff20213#32,0xfa0212e3#32]
shrincs_block loads := symRun {} (code.take 8) 0x1000#64 8
shrincs_block loop := symRun { noAlias := true } ((code.drop 8).take 13) 0x1000#64 13
shrincs_block more := symRun {} ((code.drop 21).take 3) 0x1000#64 3
def Row (s : MachineState) (k i : Nat) (g : Band) : Prop :=
  let p := W (stateAddr i)
  s.getMem p = pair (cap k i) (md k i) ∧ s.getMem (p+8) = pair (g.e k i) (g.b k i) ∧
  s.getMem (p+16) = W (head k i) ∧ s.getMem (p+24) = 0 ∧ s.getMem (p+32) = 0 ∧
  s.getMem (p+40) = W (ptr k i) ∧ s.getMem (p+48) = W (radix (md k i))
structure CursorAt (s : MachineState) (k i : Nat) (g : Band) : Prop where
  dst : s.getReg .x9 = W (stateAddr i)
  inc : s.getReg .x5 = 65536
  caps : s.getReg .x13 = pair (cap k g.lo) (md k g.lo)
  addrs : s.getReg .x14 = pair (g.e k i) (g.b k i)
  hdr : s.getReg .x15 = W (head k g.lo + (i-g.lo)*65536)
  tips : s.getReg .x16 = W (ptr k g.lo + (i-g.lo)*ds k g.lo)
  rem : s.getReg .x17 = W (radix (md k g.lo))
  stride : s.getReg .x18 = pair (es k g.lo) (bs k g.lo)
  step : s.getReg .x19 = W (ds k g.lo)
  count : s.getReg .x20 = W (g.hi-i)
variable {im : Image} {pc : Word} {k i a n : Nat} {s t : MachineState} {g : Band}
theorem decrement (h : n+1 < 2^64) :
    (W (n+1) + 0xffffffffffffffff#64 != 0#64) = decide (n ≠ 0) := by
  rw [W,bv_add_neg_one h]
  have z : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := by
    rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega)]; rfl
  apply Bool.eq_iff_iff.mpr; simp only [bne_iff_ne,ne_eq,z,decide_eq_true_eq]
abbrev changed := [Reg.x9,.x13,.x14,.x15,.x16,.x17,.x18,.x19,.x20]
theorem turn (hc : CodeAt im pc code) (hp : s.pc = pc+32) (hk : k < 4)
    (hg : Good k g) (a : g.lo ≤ i) (z : i < g.hi) (r : CursorAt s k i g) :
    ∃ t, Steps im s 13 13 t ∧ t.pc = (if i+1 = g.hi then pc+84 else pc+32) ∧
      RegsPreserved changed s t ∧ CursorAt t k (i+1) g ∧ Row t k i g ∧
      MemEqOutside [(stateAddr i,stateAddr (i+1))] s t := by
  have max := (checked k hk).2.2.2.2
  have last := hg.2.2.1
  have run := symRun_reloc loop (by decide) (CodeAt.sub hc 8 13 (by decide)) s hp (by
    simp only [Result.obligs,loop.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,r.dst,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let t := loop.res.st.toState s (loop.res.pc.eval s + (pc+32-0x1000#64))
  have mem (q : Word) : t.getMem q =
      if q = W (stateAddr i)+48#64 then s.getReg .x17 else
      if q = W (stateAddr i)+40#64 then s.getReg .x16 else
      if q = W (stateAddr i)+32#64 then 0 else if q = W (stateAddr i)+24#64 then 0 else
      if q = W (stateAddr i)+16#64 then s.getReg .x15 else
      if q = W (stateAddr i)+8#64 then s.getReg .x14 else
      if q = W (stateAddr i) then s.getReg .x13 else s.getMem q := by
    simp only [t,SymState.toState_getMem,loop.res,memEval,Addr.eval,E.eval,r.dst,BitVec.add_zero]
    rfl
  have count : s.getReg .x20 = W (g.hi-(i+1)+1) := by rw [r.count]; congr 1; omega
  have sub : i+1-g.lo = i-g.lo+1 := by omega
  refine ⟨t,run,?_,SymState.regsPreserved rfl s _,⟨?_,r.inc,r.caps,?_,?_,?_,r.rem,r.stride,r.step,?_⟩,?_,?_⟩
  · simp only [t,SymState.toState_pc,loop.res,E.eval,BinOp.eval,CmpOp.eval,count,decrement (n := g.hi-(i+1)) (by omega),
      decide_eq_true_eq]
    split_ifs
    · omega
    · exact bv_reloc_off pc 32 _ 32 rfl
    · exact bv_reloc_off pc 32 _ 84 rfl
    · omega
  · change s.getReg .x9 + 64#64 = _
    rw [r.dst,W,bv_ofNat_add (stateAddr i) 64]; congr 1
  · change s.getReg .x14 + s.getReg .x18 = _
    rw [r.addrs,r.stride]
    simp only [pair,W,← BitVec.ofNat_add,Band.e,Band.b,sub,Nat.succ_mul,Nat.mul_add]
    congr 1; omega
  · change s.getReg .x15 + s.getReg .x5 = _
    rw [r.hdr,r.inc,W,show (65536 : Word) = W 65536 from rfl,← BitVec.ofNat_add,sub,Nat.succ_mul,Nat.add_assoc]
  · change s.getReg .x16 + s.getReg .x19 = _
    rw [r.tips,r.step,W,← BitVec.ofNat_add,sub,Nat.succ_mul,Nat.add_assoc]
  · change s.getReg .x20 + 0xffffffffffffffff#64 = _
    rw [count,W,bv_add_neg_one (by omega)]
  · obtain ⟨c,m,h,p⟩ := hg.same hk a z
    simp +decide only [Row,mem,c,m,h,p,r.caps,r.addrs,r.hdr,r.tips,r.rem,
      BitVec.add_right_inj,BitVec.self_eq_add_right,BitVec.add_right_eq_self,ite_false,ite_true,and_self]
  · intro q h
    have hh : q.toNat < stateAddr i ∨ stateAddr (i+1) ≤ q.toNat := h _ (List.mem_cons_self ..)
    have miss (x : Nat) (hx : x ≤ 48) : q ≠ W (stateAddr i)+W x := by
      intro eq
      rw [eq,W,← BitVec.ofNat_add,bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)] at hh
      unfold stateAddr at hh; omega
    rw [mem,if_neg (miss 48 (by decide)),if_neg (miss 40 (by decide)),if_neg (miss 32 (by decide)),
      if_neg (miss 24 (by decide)),if_neg (miss 16 (by decide)),if_neg (miss 8 (by decide)),
      if_neg (by simpa [W] using miss 0 (by decide))]
end
section
open Survive
variable {im : Image} {pc : Word} {k i a n : Nat} {s t : MachineState} {g : Band}
def Frame (s t : MachineState) (a b : Nat) :=
  MemEqOutside [(stateAddr a,stateAddr b)] s t
theorem Frame.chain {u : MachineState} {b c : Nat} (h : Frame s u a b) (j : Frame u t b c)
    (lo : a ≤ b) (hi : b ≤ c) : Frame s t a c := by
  intro p hp
  simp only [List.mem_singleton,forall_eq,stateAddr] at hp
  rw [j p (by simp [stateAddr]; omega),h p (by simp [stateAddr]; omega)]
theorem Row.keep {b : Nat} (h : Row s k i g) (f : Frame s t a b) (ha : i < a) (hi : i < 2048) :
    Row t k i g := by
  have keep (d : Nat) (hd : d ≤ 48) : t.getMem (W (stateAddr i)+W d) = s.getMem (W (stateAddr i)+W d) := by
    apply f
    rw [W,← BitVec.ofNat_add,bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
    simp [stateAddr]; omega
  have base : t.getMem (W (stateAddr i)) = s.getMem (W (stateAddr i)) := by simpa [W] using keep 0 (by decide)
  unfold Row; dsimp only
  change _ ∧ t.getMem (W (stateAddr i)+8#64) = _ ∧ t.getMem (W (stateAddr i)+16#64) = _ ∧ t.getMem (W (stateAddr i)+24#64) = _ ∧ t.getMem (W (stateAddr i)+32#64) = _ ∧ t.getMem (W (stateAddr i)+40#64) = _ ∧ t.getMem (W (stateAddr i)+48#64) = _
  rw [base,keep 8 (by decide),keep 16 (by decide),keep 24 (by decide),keep 32 (by decide),
    keep 40 (by decide),keep 48 (by decide)]
  exact h
theorem inner {s : MachineState} {i : Nat} (hc : CodeAt im pc code) (hp : s.pc = pc+32) (hk : k < 4)
    (hg : Good k g) (a : g.lo ≤ i) (z : i < g.hi) (r : CursorAt s k i g) :
    ∃ t, Steps im s (13*(g.hi-i)) (13*(g.hi-i)) t ∧ t.pc = pc+84 ∧
      RegsPreserved changed s t ∧ t.getReg .x9 = W (stateAddr g.hi) ∧
      (∀ j, i ≤ j → j < g.hi → Row t k j g) ∧ Frame s t i g.hi := by
  obtain ⟨u,run,pu,gu,rr,row,fu⟩ := turn hc hp hk hg a z r
  have max := (checked k hk).2.2.2.2
  have last := hg.2.2.1
  by_cases e : i+1 = g.hi
  · rw [if_pos e] at pu
    rw [show g.hi-i = 1 by omega,← e]
    exact ⟨u,run,pu,gu,rr.dst,fun j x y => by rw [show j = i by omega]; exact row,fu⟩
  rw [if_neg e] at pu
  obtain ⟨t,rt,pt,gt,dt,rows,ft⟩ := inner hc pu hk hg (by omega : g.lo ≤ i+1) (by omega) rr
  rw [show 13*(g.hi-i) = 13+13*(g.hi-(i+1)) by omega]
  refine ⟨t,run.trans rt,pt,fun x h => (gt x h).trans (gu x h),dt,?_,
    Frame.chain fu ft (by omega) (by omega)⟩
  intro j x y
  by_cases eq : j = i
  · subst j; exact row.keep ft (by omega) (by omega)
  exact rows j (by omega) y
termination_by g.hi-i
decreasing_by omega
def record (k : Nat) (g : Band) := wordsLE [
  cap k g.lo+2^32*md k g.lo,g.ent+2^32*g.buf,head k g.lo,ptr k g.lo,radix (md k g.lo),
  es k g.lo+2^32*bs k g.lo,ds k g.lo,g.hi-g.lo]
def table (k : Nat) (xs : List Band) := xs.flatMap (record k)
theorem record_len : (record k g).length = 64 := by rw [record,wordsLE_length]; rfl
theorem table_len (xs : List Band) : (table k xs).length = 64*xs.length := by
  induction xs with
  | nil => rfl
  | cons g xs ih =>
    rw [show table k (g::xs) = record k g ++ table k xs from rfl,List.length_append,record_len,
      List.length_cons,ih]; omega
theorem pop {n : Nat} {tail : List Byte} (h : DataAt (bytesLE n 8 ++ tail) a s) :
    s.getMem (W a) = W n ∧ DataAt tail (a+8) s := by
  have len : (bytesLE n 8).length = 8 := rfl
  constructor
  · have u := h 0 (by rw [List.length_append,len]; omega)
    rw [Nat.mul_zero,Nat.add_zero,List.drop_zero,show (bytesLE n 8 ++ tail).take 8 = bytesLE n 8 from (show (bytesLE n 8 ++ tail).take (bytesLE n 8).length = bytesLE n 8 by rw [List.take_append_length]),WDp.read_word] at u
    exact u
  intro i hi
  have u := h (1+i) (by rw [List.length_append,len]; omega)
  rw [show 8*(1+i) = 8 + 8*i by omega,← Nat.add_assoc,← List.drop_drop,show (bytesLE n 8 ++ tail).drop 8 = tail from (show (bytesLE n 8 ++ tail).drop (bytesLE n 8).length = tail by rw [List.drop_left])] at u
  exact u
theorem load (hc : CodeAt im pc code) (hp : s.pc = pc)
    (al : a%8 = 0) (hi : a+64 ≤ MEMORY_BYTES) (reg : s.getReg .x3 = W a)
    (dst : s.getReg .x9 = W (stateAddr g.lo)) (inc : s.getReg .x5 = 65536)
    {tail : List Byte} (h : DataAt (record k g ++ tail) a s) :
    ∃ t, Steps im s 8 8 t ∧ t.pc = pc+32 ∧ RegsPreserved changed s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ CursorAt t k g.lo g ∧ DataAt tail (a+64) s := by
  simp only [record,wordsLE,List.flatMap_cons,List.flatMap_nil,List.append_assoc,List.nil_append] at h
  obtain ⟨x,h⟩ := pop h
  obtain ⟨y,h⟩ := pop h
  obtain ⟨z,h⟩ := pop h
  obtain ⟨u,h⟩ := pop h
  obtain ⟨v,h⟩ := pop h
  obtain ⟨w,h⟩ := pop h
  obtain ⟨m,h⟩ := pop h
  obtain ⟨n,h⟩ := pop h
  have run := symRun_reloc loads (by decide) (CodeAt.sub hc 0 8 (by decide)) s
    (by simpa using hp) (by
      unfold MEMORY_BYTES at hi
      simp only [Result.obligs,loads.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,reg,W,
        accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
      omega)
  refine ⟨_,run,bv_reloc_off pc (BitVec.ofNat 64 (4*0)) _ 32 (by simp [loads.res,E.eval]),SymState.regsPreserved rfl s _,fun _ => rfl,
    ⟨dst,inc,?_,?_,?_,?_,?_,?_,?_,?_⟩,h⟩
  all_goals
    simp only [SymState.toState_getReg,loads.res,RegFile.get,E.eval,BinOp.eval,reg,Band.e,Band.b,
      Nat.sub_self,Nat.zero_mul,Nat.add_zero,W,bv_ofNat_add a 8,bv_ofNat_add a 16,bv_ofNat_add a 24,
      bv_ofNat_add a 32,bv_ofNat_add a 40,bv_ofNat_add a 48,bv_ofNat_add a 56]
  exacts [x,y,z,u,v,w,m,n]
end
section
open Survive
variable {im : Image} {pc : Word} {k i a n : Nat} {s t : MachineState} {g : Band}
theorem advance (hc : CodeAt im pc code) (hp : s.pc = pc+84)
    (reg : s.getReg .x3 = W a) (r : s.getReg .x4 = W (n+1)) (h : n+1 < 2^64) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = (if n = 0 then pc+96 else pc) ∧
      t.getReg .x3 = W (a+64) ∧ t.getReg .x4 = W n ∧
      RegsPreserved [.x3,.x4] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  refine ⟨_,symRun_reloc more (by decide) (CodeAt.sub hc 21 3 (by decide)) s hp trivial,
    ?_,?_,?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · simp only [SymState.toState_pc,more.res,E.eval,BinOp.eval,CmpOp.eval,r,decrement h,decide_eq_true_eq]
    by_cases hn : n = 0
    · rw [if_neg (not_not.mpr hn),if_pos hn]; exact bv_reloc_off pc 84 _ 96 rfl
    · rw [if_pos hn,if_neg hn]
      exact (bv_reloc_off pc 84 _ 0#64 rfl).trans (BitVec.add_zero _)
  · change s.getReg .x3+64#64 = _
    rw [reg]; exact bv_ofNat_add _ _
  · change s.getReg .x4+0xffffffffffffffff#64 = _
    rw [r]; exact bv_add_neg_one h
abbrev regs := Reg.x3 :: Reg.x4 :: changed
theorem outer (hc : CodeAt im pc code) (hk : k < 4) (xs : List Band)
    {e b : Nat} (ok : check k xs i e b = true)
    (hp : s.pc = (if xs.length = 0 then pc+96 else pc))
    (al : a%8 = 0) (lo : 0x60000 ≤ a) (hi : a+64*xs.length ≤ MEMORY_BYTES)
    (reg : s.getReg .x3 = W a) (count : s.getReg .x4 = W xs.length)
    (dst : s.getReg .x9 = W (stateAddr i)) (inc : s.getReg .x5 = 65536)
    (h : DataAt (table k xs) a s) :
    let cost := 11*xs.length + 13*(2*htN k-i)
    ∃ t, Steps im s cost cost t ∧ t.pc = pc+96 ∧ RegsPreserved regs s t ∧
      (∀ j, i ≤ j → j < 2*htN k → Row t k j (seek j xs)) ∧ Frame s t i (2*htN k) := by
  induction xs generalizing s a i e b with
  | nil =>
    simp [check] at ok
    subst i
    simp only [List.length_nil,ite_true,Nat.sub_self,Nat.mul_zero,Nat.add_zero] at hp ⊢
    exact ⟨s,Steps.refl _,hp,fun _ _ => rfl,fun _ l u => by omega,fun _ _ => rfl⟩
  | cons g xs ih =>
    simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨hg,rfl⟩,_⟩,_⟩,tail⟩ := ok
    simp only [List.length_cons,Nat.succ_ne_zero,ite_false] at hp hi count ⊢
    have max := (checked k hk).2.2.2.2
    have last := hg.2.2.1
    have pos := hg.2.1
    have top : MEMORY_BYTES = 2^24 := rfl
    obtain ⟨u,ru,pu,gu,mu,init,data⟩ := load hc hp al (by omega) reg dst inc
      (show DataAt (record k g ++ table k xs) a s from h)
    obtain ⟨v,rv,pv,gv,dv,rows,fv⟩ := inner hc pu hk hg le_rfl pos init
    have same (r : Reg) (hr : r ∉ changed) := (gv _ hr).trans (gu _ hr)
    obtain ⟨w,rw',pw,aw,nw,gw,mw⟩ := advance hc pv ((same .x3 (by decide)).trans reg)
      ((same .x4 (by decide)).trans count) (by omega)
    have keep : Frame s w g.lo g.hi := by
      intro p hp
      rw [mw,fv p hp,mu]
    have rest : DataAt (table k xs) (a+64) w := by
      intro j hj
      rw [table_len] at hj
      rw [mw,fv _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [stateAddr]; omega)]
      rw [mu]
      exact data j (by rw [table_len]; exact hj)
    obtain ⟨t,rt,pt,gt,out,ft⟩ := ih tail pw (by omega) (by omega) (by omega)
      aw nw ((gw _ (by decide)).trans dv) ((gw _ (by decide)).trans ((same _ (by decide)).trans inc)) rest
    rw [show 11*(xs.length+1)+13*(2*htN k-g.lo) =
      8+13*(g.hi-g.lo)+3+(11*xs.length+13*(2*htN k-g.hi)) by omega]
    refine ⟨t,((ru.trans rv).trans rw').trans rt,pt,?_,?_,Frame.chain keep ft pos.le last⟩
    · intro r hr
      have nr := hr
      simp only [regs,List.mem_cons,not_or] at nr
      exact (gt r hr).trans ((gw _ (by simp [nr.1,nr.2.1])).trans (same _ (fun h => hr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))))
    · intro j jl jh
      rw [seek]
      split
      · have row : Row w k j g := by simp only [Row,mw]; exact rows j jl (by assumption)
        exact row.keep ft (by assumption) (by omega)
      · exact out j (by omega) jh
end
section
open Survive
variable {im : Image} {pc : Word} {k i a n : Nat} {s t : MachineState} {g : Band}
theorem split32 {x y : Nat} (hx : x < 2^32) (hy : y < 2^32) :
    (extractWord32 (pair x y) 0).toNat = x ∧ (extractWord32 (pair x y) 1).toNat = y := by
  simp [extractWord32,pair,W,Nat.shiftRight_eq_div_pow]
  omega
def Written (s : MachineState) (k : Nat) :=
  ∀ i, 1 ≤ i → i < 2*htN k → Row s k i (seek i (bands k))
theorem Written.slots (h : Written s k) (hk : k < 4) (lo : 1 ≤ i) (hi : i < 2*htN k) :
    let g := seek i (bands k)
    (extractWord32 (s.getMem (W (stateAddr i))) 0).toNat = cap k i ∧
    (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = g.e k i ∧
    (extractWord32 (s.getMem (W (stateAddr i))) 1).toNat = md k i ∧
    (extractWord32 (s.getMem (W (stateAddr i+8))) 1).toNat = g.b k i := by
  obtain ⟨check',_,base',_⟩ := checked k hk
  let g := seek i (bands k)
  obtain ⟨hg,x,y,_⟩ := locate check' lo hi
  change Good k g at hg
  change i < g.hi at y
  obtain ⟨c,m,_⟩ := hg.same hk x y
  obtain ⟨_,_,_,_,_,_,_,fe,fb,hc,_,hm,_⟩ := hg
  have be : g.e k i ≤ g.e k g.hi := Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have bb : g.b k i ≤ g.b k g.hi := Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have bc := split32 (x := cap k i) (y := md k i) (by omega) (by omega)
  have ba := split32 (x := g.e k i) (y := g.b k i) (by omega) (by split at fb <;> omega)
  have r := h i lo hi
  dsimp only
  have e : s.getMem (W (stateAddr i+8)) = pair (g.e k i) (g.b k i) := by
    rw [W,← bv_ofNat_add]; exact r.2.1
  rw [e,r.1]
  exact ⟨bc.1,ba.1,bc.2,ba.2⟩
theorem Written.linear {l : Fin 4} (h : Written s l) (tree : Nat) :
    LinearRows (plan l tree) s := by
  have hk := l.isLt
  have w := (checked _ hk).2.2.2
  constructor
  · intro j jl jh
    have slots := h.slots hk (by omega : 1 ≤ j) jh
    exact ⟨slots.1,slots.2.1⟩
  · intro j jl jh
    change htN l ≤ j at jl
    obtain ⟨_,_,hdr,_,_,tips,_⟩ := h j (by omega) jh
    dsimp only
    refine ⟨?_,?_,?_⟩
    · change cap l j = _
      simp only [cap,TopE.limit,if_neg (by omega : ¬4 ≤ l.val),(TopE.ht_rows _ hk).1,if_pos jl]; rfl
    · rw [← bv_ofNat_add (stateAddr j) 16]; refine hdr.trans ?_; rw [head,if_pos jl]; rfl
    · rw [← bv_ofNat_add (stateAddr j) 40]; refine tips.trans ?_; rw [ptr,if_pos jl]; rfl
  · intro j jl jh
    change j < htN l at jh
    have slots := h.slots hk jl (by omega)
    obtain ⟨_,_,hdr,_,_,tips,rem⟩ := h j jl (by omega)
    obtain ⟨_,nz,small,_⟩ := (plan_valid l tree).2 j jl jh
    change 0 < md l j at nz
    change md l j ≤ 2^20 at small
    refine ⟨rfl,rfl,⟨by unfold stateAddr; omega,by unfold stateAddr; omega,
      slots.2.2.1,slots.2.2.2,?_⟩,?_,?_⟩
    · rw [← bv_ofNat_add (stateAddr j) 48]; refine (congrArg BitVec.toNat rem).trans ?_; rw [radix,if_neg nz.ne',W,
        bv_ofNat_toNat_of_lt ((Nat.mod_lt _ nz).trans_le (by omega))]
      rfl
    · rw [← bv_ofNat_add (stateAddr j) 40]; refine tips.trans ?_; rw [ptr,if_neg (by omega)]; rfl
    · intro nr
      rw [← bv_ofNat_add (stateAddr j) 16]; refine hdr.trans ?_; rw [head,if_neg (by omega),if_neg nr]; rfl
def Zeroed (d : WalkPlan) (s : MachineState) :=
  ∀ i, 1 ≤ i → i < 2*d.width →
    s.getMem (W (stateAddr i+24)) = 0 ∧ s.getMem (W (stateAddr i+32)) = 0
def cost (k : Nat) := 11*(bands k).length + 13*(2*htN k-1)
def data (k : Nat) := table k (bands k)
theorem cost_bound (hk : k < 4) : cost k ≤ 25933 := by
  have := checked k hk
  unfold cost
  omega
theorem run (hc : CodeAt im pc code) (hp : s.pc = pc) (l : Fin 4) (tree : Nat)
    (al : a%8 = 0) (lo : 0x60000 ≤ a) (hi : a+(data l).length ≤ MEMORY_BYTES)
    (reg : s.getReg .x3 = W a) (count : s.getReg .x4 = W (bands l).length)
    (dst : s.getReg .x9 = W (stateAddr 1)) (inc : s.getReg .x5 = 65536)
    (h : DataAt (data l) a s) :
    ∃ t, Steps im s (cost l) (cost l) t ∧ t.pc = pc+96 ∧ RegsPreserved regs s t ∧
      MemEqOutside [(0x40000,(plan l tree).rowEnd)] s t ∧ LinearRows (plan l tree) t ∧
      Zeroed (plan l tree) t := by
  rw [data,table_len] at hi
  have nonempty : (bands l).length ≠ 0 := by fin_cases l <;> decide
  obtain ⟨t,run,pt,gt,out,f⟩ := outer hc l.isLt _ (checked _ l.isLt).1
    (by rw [if_neg nonempty]; exact hp) al lo hi reg count dst inc h
  refine ⟨t,run,pt,gt,?_,Written.linear out tree,?_⟩
  · have u := (plan l tree).bounds.2.2.2.1
    change 0x40000 + 128*htN l ≤ _ at u
    intro p hp
    apply f
    simp only [List.mem_singleton,forall_eq,stateAddr] at hp ⊢
    omega
  · intro j jl jh
    obtain ⟨_,_,_,z,w,_⟩ := out j jl jh
    rw [W,← bv_ofNat_add (stateAddr j) 24,← bv_ofNat_add (stateAddr j) 32]
    exact ⟨z,w⟩
end
section
open Survive
variable {im : Image} {pc : Word} {a : Nat} {s t : MachineState}
def beginCode : List (BitVec 32) := [
  0x0001b303#32,0x0081b383#32,0x0101bf03#32,0x0181b203#32,
  0x02018193#32,0x000404b7#32,0x04048493#32,0x000102b7#32]
def program := beginCode ++ code
def book (l : Fin 4) :=
  wordsLE [(plan l 0).bucket 1,(plan l 0).clearEnd,mTop l,(bands l).length] ++ data l
theorem book_length (l : Fin 4) : (book l).length = 32 + 64*(bands l).length := by
  rw [book,List.length_append,wordsLE_length,data,table_len]; rfl
shrincs_block beginBlock := symRun {} beginCode 0x1000#64 8
abbrev startRegs := [Reg.x3,.x4,.x5,.x6,.x7,.x9,.x30]
theorem begin_run (hc : CodeAt im pc beginCode) (hp : s.pc = pc)
    (l : Fin 4) (al : a%8 = 0) (hi : a+(book l).length ≤ MEMORY_BYTES)
    (reg : s.getReg .x3 = W a) (h : DataAt (book l) a s) :
    ∃ t, Steps im s 8 8 t ∧ t.pc = pc+32 ∧ RegsPreserved startRegs s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x3 = W (a+32) ∧
      t.getReg .x4 = W (bands l).length ∧ t.getReg .x5 = 65536 ∧
      t.getReg .x9 = W (stateAddr 1) ∧ t.getReg .x6 = W ((plan l 0).bucket 1) ∧
      t.getReg .x7 = W (plan l 0).clearEnd ∧ t.getReg .x30 = W (mTop l) ∧ DataAt (data l) (a+32) s := by
  rw [book_length] at hi
  simp only [book,wordsLE,List.flatMap_cons,List.flatMap_nil,List.append_assoc,List.nil_append] at h
  obtain ⟨x,h⟩ := pop h
  obtain ⟨y,h⟩ := pop h
  obtain ⟨z,h⟩ := pop h
  obtain ⟨n,h⟩ := pop h
  have run := symRun_reloc beginBlock (by decide) hc s hp (by
    unfold MEMORY_BYTES at hi
    simp only [Result.obligs,beginBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,reg,W,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  refine ⟨_,run,bv_reloc_pc0 pc 32,SymState.regsPreserved rfl s _,fun _ => rfl,
    ?_,?_,rfl,rfl,?_,?_,?_,h⟩
  all_goals
    simp only [SymState.toState_getReg,beginBlock.res,RegFile.get,E.eval,BinOp.eval,reg,W,
      bv_ofNat_add a 8,bv_ofNat_add a 16,bv_ofNat_add a 24,bv_ofNat_add a 32]
  exacts [n,x,y,z]
def clob := startRegs ++ regs
theorem prepare (hc : CodeAt im pc program) (hp : s.pc = pc)
    (l : Fin 4) (tree : Nat) (al : a%8 = 0) (lo : 0x60000 ≤ a)
    (hi : a+(book l).length ≤ MEMORY_BYTES) (reg : s.getReg .x3 = W a)
    (h : DataAt (book l) a s) :
    let d := plan l tree
    ∃ t, Steps im s (8+cost l) (8+cost l) t ∧ t.pc = pc+128 ∧ RegsPreserved clob s t ∧
      MemEqOutside [(0x40000,d.rowEnd)] s t ∧ LinearRows d t ∧ Zeroed d t ∧
      t.getReg .x6 = W (d.bucket 1) ∧ t.getReg .x7 = W d.clearEnd ∧ t.getReg .x30 = W (mTop l) := by
  have pre : CodeAt im pc beginCode := by
    have e := CodeAt.sub hc 0 8 (by decide)
    rwa [show pc+BitVec.ofNat 64 (4*0) = pc from BitVec.add_zero _] at e
  obtain ⟨u,ru,pu,gu,mu,addr,count,inc,dst,x,y,z,data'⟩ := begin_run pre hp l al hi reg h
  have tail : CodeAt im (pc+32) code := CodeAt.sub hc 8 24 (by decide)
  have size : a+32+(data l).length ≤ MEMORY_BYTES := by
    rw [book_length] at hi
    rw [data,table_len]; omega
  obtain ⟨t,rt,pt,gt,mt,rows,zero⟩ := run tail pu l tree (by omega) (by omega) size addr count dst inc
    (by intro j hj; rw [mu]; exact data' j hj)
  refine ⟨t,ru.trans rt,pt.trans (BitVec.add_assoc pc 32 96),?_,?_,rows,zero,
    (gt _ (by decide)).trans x,(gt _ (by decide)).trans y,(gt _ (by decide)).trans z⟩
  · intro r hr
    simp only [clob,List.mem_append,not_or] at hr
    exact (gt _ hr.2).trans (gu _ hr.1)
  · intro p outside
    exact (mt p outside).trans (mu p)
def gridHole13 : List (BitVec 32) := [0x0002ce03#32, 0x25c33023#32, 0x00128293#32, 0x00830313#32, 0xfe7298e3#32, 0x000b0513#32, 0x000a0593#32, 0x00040613#32, 0xfff00693#32, 0x012a1463#32, 0x00098693#32, 0x017a1733#32, 0x8f9fe06f#32]
def turnBackSg : List (BitVec 32) := [0x04018193#32, 0x03408067#32]
def turnPatchSg : List (BitVec 32) := (code.drop 8).take 13 ++ turnBackSg
def codeSg : List (BitVec 32) := code.take 8 ++ [0x861ff0ef#32] ++ gridHole13 ++ code.drop 22
def programSg : List (BitVec 32) := beginCode ++ codeSg
theorem programSg_length : programSg.length = 32 := rfl
def costSg (k : Nat) := cost k + 2 * (bands k).length
theorem costSg_bound {k : Nat} (hk : k < 4) : costSg k ≤ 25961 := by
  have := checked k hk
  unfold costSg cost
  omega
theorem top_bounds_sg : costSg 3 = 10868 := rfl
shrincs_block callTurnSg := symRun {} [0x861ff0ef#32] 0x3050#64 1
shrincs_block turnBackSgB := symRun {} turnBackSg 0x28e4#64 2
shrincs_block moreSgB := symRun {} (code.drop 22) 0x3088#64 2
theorem turnLoop {im : Image} {pc : Word} {k i : Nat} {s : MachineState} {g : Band}
    (hc : CodeAt im pc ((code.drop 8).take 13)) (hp : s.pc = pc) (hk : k < 4)
    (hg : Good k g) (a : g.lo ≤ i) (z : i < g.hi) (r : CursorAt s k i g) :
    ∃ t, Steps im s 13 13 t ∧ t.pc = (if i+1 = g.hi then pc+52 else pc) ∧
      RegsPreserved changed s t ∧ CursorAt t k (i+1) g ∧ Row t k i g ∧ Frame s t i (i+1) := by
  have max := (checked k hk).2.2.2.2
  have last := hg.2.2.1
  have run := symRun_reloc loop (by decide) hc s hp (by
    simp only [Result.obligs,loop.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,r.dst,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let t := loop.res.st.toState s (loop.res.pc.eval s + (pc-0x1000#64))
  have mem (q : Word) : t.getMem q =
      if q = W (stateAddr i)+48#64 then s.getReg .x17 else if q = W (stateAddr i)+40#64 then s.getReg .x16 else
      if q = W (stateAddr i)+32#64 then 0 else if q = W (stateAddr i)+24#64 then 0 else
      if q = W (stateAddr i)+16#64 then s.getReg .x15 else if q = W (stateAddr i)+8#64 then s.getReg .x14 else
      if q = W (stateAddr i) then s.getReg .x13 else s.getMem q := by
    simp only [t,SymState.toState_getMem,loop.res,memEval,Addr.eval,E.eval,r.dst,BitVec.add_zero]
    rfl
  have count : s.getReg .x20 = W (g.hi-(i+1)+1) := by rw [r.count]; congr 1; omega
  have sub : i+1-g.lo = i-g.lo+1 := by omega
  refine ⟨t,run,?_,SymState.regsPreserved rfl s _,⟨?_,r.inc,r.caps,?_,?_,?_,r.rem,r.stride,r.step,?_⟩,?_,?_⟩
  · simp only [t,SymState.toState_pc,loop.res,E.eval,BinOp.eval,CmpOp.eval,count,decrement (n := g.hi-(i+1)) (by omega),
      decide_eq_true_eq]
    split_ifs
    · omega
    · exact (bv_reloc_pc0 pc 0).trans (BitVec.add_zero _)
    · exact bv_reloc_pc0 pc 52
    · omega
  · change s.getReg .x9 + 64#64 = _
    rw [r.dst,W,bv_ofNat_add (stateAddr i) 64]; congr 1
  · change s.getReg .x14 + s.getReg .x18 = _
    rw [r.addrs,r.stride]
    simp only [pair,W,← BitVec.ofNat_add,Band.e,Band.b,sub,Nat.succ_mul,Nat.mul_add]
    congr 1; omega
  · change s.getReg .x15 + s.getReg .x5 = _
    rw [r.hdr,r.inc,W,show (65536 : Word) = W 65536 from rfl,← BitVec.ofNat_add,sub,Nat.succ_mul,Nat.add_assoc]
  · change s.getReg .x16 + s.getReg .x19 = _
    rw [r.tips,r.step,W,← BitVec.ofNat_add,sub,Nat.succ_mul,Nat.add_assoc]
  · change s.getReg .x20 + 0xffffffffffffffff#64 = _
    rw [count,W,bv_add_neg_one (by omega)]
  · obtain ⟨c,m,h,p⟩ := hg.same hk a z
    simp +decide only [Row,mem,c,m,h,p,r.caps,r.addrs,r.hdr,r.tips,r.rem,
      BitVec.add_right_inj,BitVec.self_eq_add_right,BitVec.add_right_eq_self,ite_false,ite_true,and_self]
  · intro q h
    have hh : q.toNat < stateAddr i ∨ stateAddr (i+1) ≤ q.toNat := h _ (List.mem_cons_self ..)
    have miss (x : Nat) (hx : x ≤ 48) : q ≠ W (stateAddr i)+W x := by
      intro eq
      rw [eq,W,← BitVec.ofNat_add,bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)] at hh
      unfold stateAddr at hh; omega
    rw [mem,if_neg (miss 48 (by decide)),if_neg (miss 40 (by decide)),if_neg (miss 32 (by decide)),
      if_neg (miss 24 (by decide)),if_neg (miss 16 (by decide)),if_neg (miss 8 (by decide)),
      if_neg (by simpa [W] using miss 0 (by decide))]
theorem innerLoop {im : Image} {pc : Word} {k : Nat} {g : Band} {s : MachineState} {i : Nat}
    (hc : CodeAt im pc ((code.drop 8).take 13)) (hp : s.pc = pc) (hk : k < 4)
    (hg : Good k g) (a : g.lo ≤ i) (z : i < g.hi) (r : CursorAt s k i g) :
    ∃ t, Steps im s (13*(g.hi-i)) (13*(g.hi-i)) t ∧ t.pc = pc+52 ∧
      RegsPreserved changed s t ∧ t.getReg .x9 = W (stateAddr g.hi) ∧
      (∀ j, i ≤ j → j < g.hi → Row t k j g) ∧ Frame s t i g.hi := by
  obtain ⟨u,run,pu,gu,rr,row,fu⟩ := turnLoop hc hp hk hg a z r
  have max := (checked k hk).2.2.2.2
  have last := hg.2.2.1
  by_cases e : i+1 = g.hi
  · rw [if_pos e] at pu
    rw [show g.hi-i = 1 by omega,← e]
    exact ⟨u,run,pu,gu,rr.dst,fun j x y => by rw [show j = i by omega]; exact row,fu⟩
  rw [if_neg e] at pu
  obtain ⟨t,rt,pt,gt,dt,rows,ft⟩ := innerLoop hc pu hk hg (by omega : g.lo ≤ i+1) (by omega) rr
  rw [show 13*(g.hi-i) = 13+13*(g.hi-(i+1)) by omega]
  refine ⟨t,run.trans rt,pt,fun x h => (gt x h).trans (gu x h),dt,?_,
    Frame.chain fu ft (by omega) (by omega)⟩
  intro j x y
  by_cases eq : j = i
  · subst j
    exact row.keep ft (by omega) (by omega)
  exact rows j (by omega) y
termination_by g.hi-i
decreasing_by omega
abbrev regsSg := Reg.x1 :: regs
def clobSg := Reg.x1 :: clob
theorem outerSg {im : Image} {k i a : Nat} {s : MachineState}
    (tp : CodeAt im 0x28b0 turnPatchSg) (hc : CodeAt im 0x3030 codeSg) (hk : k < 4) (xs : List Band)
    {e b : Nat} (ok : check k xs i e b = true)
    (hp : s.pc = (if xs.length = 0 then 0x3090#64 else 0x3030#64))
    (al : a%8 = 0) (lo : 0x60000 ≤ a) (hi : a+64*xs.length ≤ MEMORY_BYTES)
    (reg : s.getReg .x3 = W a) (count : s.getReg .x4 = W xs.length)
    (dst : s.getReg .x9 = W (stateAddr i)) (inc : s.getReg .x5 = 65536)
    (h : DataAt (table k xs) a s) :
    let cost := 13*xs.length + 13*(2*htN k-i)
    ∃ t, Steps im s cost cost t ∧ t.pc = 0x3090#64 ∧ RegsPreserved regsSg s t ∧
      (∀ j, i ≤ j → j < 2*htN k → Row t k j (seek j xs)) ∧ Frame s t i (2*htN k) := by
  induction xs generalizing s a i e b with
  | nil =>
    simp [check] at ok
    subst i
    simp only [List.length_nil,ite_true,Nat.sub_self,Nat.mul_zero,Nat.add_zero] at hp ⊢
    exact ⟨s,Steps.refl _,hp,fun _ _ => rfl,fun _ l u => by omega,fun _ _ => rfl⟩
  | cons g xs ih =>
    simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨hg,rfl⟩,_⟩,_⟩,tail⟩ := ok
    simp only [List.length_cons,Nat.succ_ne_zero,ite_false] at hp hi count ⊢
    have max := (checked k hk).2.2.2.2
    have last := hg.2.2.1
    have pos := hg.2.1
    have top : MEMORY_BYTES = 2^24 := rfl
    have hcLd : CodeAt im 0x3030 (code.take 8) := by
      have h0 := CodeAt.sub hc 0 8 (by decide)
      rwa [show (codeSg.drop 0).take 8 = code.take 8 by decide, BitVec.add_zero] at h0
    have runLd := symRun_reloc loads (by decide) hcLd s hp (by
      have hi1 : a+64 ≤ MEMORY_BYTES := by omega
      unfold MEMORY_BYTES at hi1
      simp only [Result.obligs,loads.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,reg,W,
        accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
      omega)
    let u := loads.res.st.toState s (loads.res.pc.eval s + (0x3030#64 - 0x1000#64))
    have gu : RegsPreserved changed s u := SymState.regsPreserved rfl s _
    have mu : ∀ p, u.getMem p = s.getMem p := fun _ => rfl
    have pu : u.pc = 0x3050#64 := bv_reloc_pc0 0x3030#64 32
    have hrec : DataAt (record k g ++ table k xs) a s := h
    simp only [record,wordsLE,List.flatMap_cons,List.flatMap_nil,List.append_assoc,List.nil_append] at hrec
    obtain ⟨hx0,hrec⟩ := pop hrec; obtain ⟨hx1,hrec⟩ := pop hrec; obtain ⟨hx2,hrec⟩ := pop hrec
    obtain ⟨hx3,hrec⟩ := pop hrec; obtain ⟨hx4,hrec⟩ := pop hrec; obtain ⟨hx5,hrec⟩ := pop hrec
    obtain ⟨hx6,hrec⟩ := pop hrec; obtain ⟨hx7,data⟩ := pop hrec
    have init : CursorAt u k g.lo g := by
      refine ⟨dst,inc,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        simp only [u,SymState.toState_getReg,loads.res,RegFile.get,E.eval,BinOp.eval,reg,Band.e,Band.b,W,
          bv_ofNat_add a 8,bv_ofNat_add a 16,bv_ofNat_add a 24,bv_ofNat_add a 32,
          bv_ofNat_add a 40,bv_ofNat_add a 48,bv_ofNat_add a 56,Nat.sub_self,Nat.zero_mul,Nat.add_zero]
      exacts [hx0,hx1,hx2,hx3,hx4,hx5,hx6,hx7]
    have hcCall : CodeAt im 0x3050 [0x861ff0ef#32] := by
      have h0 := CodeAt.sub hc 8 1 (by decide)
      rwa [show (codeSg.drop 8).take 1 = [0x861ff0ef#32] by decide] at h0
    have rCall := symRun_sound callTurnSg hcCall u pu trivial
    let u1 := callTurnSg.res.toState u
    have gu1 : RegsPreserved [.x1] u u1 := SymState.regsPreserved rfl u _
    have u1_x1 : u1.getReg .x1 = 0x3054#64 := rfl
    have init1 : CursorAt u1 k g.lo g := by
      obtain ⟨c1,c2,c3,c4,c5,c6,c7,c8,c9,c10⟩ := init
      exact ⟨(gu1 _ (by decide)).trans c1,(gu1 _ (by decide)).trans c2,(gu1 _ (by decide)).trans c3,
        (gu1 _ (by decide)).trans c4,(gu1 _ (by decide)).trans c5,(gu1 _ (by decide)).trans c6,
        (gu1 _ (by decide)).trans c7,(gu1 _ (by decide)).trans c8,(gu1 _ (by decide)).trans c9,
        (gu1 _ (by decide)).trans c10⟩
    have htpL : CodeAt im 0x28b0 ((code.drop 8).take 13) := by
      have h0 := CodeAt.sub tp 0 13 (by decide)
      rwa [show (turnPatchSg.drop 0).take 13 = (code.drop 8).take 13 by decide, BitVec.add_zero] at h0
    obtain ⟨v,rv,pv,gv,dv,rows,fv⟩ := innerLoop htpL (s := u1) rfl hk hg le_rfl pos init1
    have same (r : Reg) (hr : r ∉ changed) (hr1 : r ≠ .x1) : v.getReg r = s.getReg r :=
      (gv r hr).trans ((gu1 r (by simp [hr1])).trans (gu r hr))
    have vx1 : v.getReg .x1 = 0x3054#64 := (gv .x1 (by decide)).trans u1_x1
    have htpB : CodeAt im 0x28e4 turnBackSg := by
      have h0 := CodeAt.sub tp 13 2 (by decide)
      rwa [show (turnPatchSg.drop 13).take 2 = turnBackSg by decide] at h0
    have rBack := symRun_sound turnBackSgB htpB v (pv.trans (by decide)) trivial
    let v1 := turnBackSgB.res.toState v
    have gv1 : RegsPreserved [.x3] v v1 := SymState.regsPreserved rfl v _
    have pv1 : v1.pc = 0x3088#64 := by
      simp only [v1,Result.toState_pc,turnBackSgB.res,E.eval,BinOp.eval,vx1]; decide
    have av1 : v1.getReg .x3 = W (a+64) := by
      simp only [v1,Result.toState_getReg,turnBackSgB.res,RegFile.get,E.eval,BinOp.eval,
        same .x3 (by decide) (by decide),reg]
      exact bv_ofNat_add _ _
    have hcMore : CodeAt im 0x3088 (code.drop 22) := by
      have hsub := CodeAt.sub hc 22 2 (by decide)
      rwa [show (codeSg.drop 22).take 2 = code.drop 22 by decide] at hsub
    have rMore := symRun_sound moreSgB hcMore v1 pv1 trivial
    let w := moreSgB.res.toState v1
    have gw : RegsPreserved [.x4] v1 w := SymState.regsPreserved rfl v1 _
    have v1_x4 : v1.getReg .x4 = W (xs.length + 1) :=
      (gv1 .x4 (by decide)).trans ((same .x4 (by decide) (by decide)).trans count)
    have nw : w.getReg .x4 = W xs.length := by
      change v1.getReg .x4 + 0xffffffffffffffff#64 = _
      rw [v1_x4]; exact bv_add_neg_one (by omega)
    have aw : w.getReg .x3 = W (a+64) := (gw .x3 (by decide)).trans av1
    have pw : w.pc = (if xs.length = 0 then 0x3090#64 else 0x3030#64) := by
      simp only [w,Result.toState_pc,moreSgB.res,E.eval,BinOp.eval,CmpOp.eval,v1_x4,
        decrement (n := xs.length) (by omega),decide_eq_true_eq]
      by_cases hn : xs.length = 0
      · rw [if_neg (not_not.mpr hn),if_pos hn]
      · rw [if_pos hn,if_neg hn]
    have mw : ∀ p, w.getMem p = v.getMem p := fun _ => rfl
    have keep : Frame s w g.lo g.hi := fun p hp => by rw [mw,fv p hp]; exact mu p
    have rest : DataAt (table k xs) (a+64) w := by
      intro j hj
      rw [table_len] at hj
      rw [mw,fv _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [stateAddr]; omega)]
      exact data j (by rw [table_len]; exact hj)
    obtain ⟨t,rt,pt,gt,out,ft⟩ := ih tail pw (by omega) (by omega) (by omega)
      aw nw ((gw _ (by decide)).trans ((gv1 _ (by decide)).trans dv))
      ((gw _ (by decide)).trans ((gv1 _ (by decide)).trans ((same .x5 (by decide) (by decide)).trans inc))) rest
    rw [show 13*(xs.length+1)+13*(2*htN k-g.lo) =
      8+1+13*(g.hi-g.lo)+2+2+(13*xs.length+13*(2*htN k-g.hi)) by omega]
    refine ⟨t,((((runLd.trans rCall).trans rv).trans rBack).trans rMore).trans rt,pt,?_,?_,Frame.chain keep ft pos.le last⟩
    · intro r hr
      exact (gt r hr).trans ((gw r (by revert hr; cases r <;> decide)).trans
        ((gv1 r (by revert hr; cases r <;> decide)).trans
          (same r (by revert hr; cases r <;> decide) (by revert hr; cases r <;> decide))))
    · intro j jl jh
      rw [seek]
      split
      · have row : Row w k j g := by simp only [Row,mw]; exact rows j jl (by assumption)
        exact row.keep ft (by assumption) (by omega)
      · exact out j (by omega) jh
theorem prepareSg {im : Image} {a : Nat} {s : MachineState}
    (tp : CodeAt im 0x28b0 turnPatchSg) (hc : CodeAt im 0x3010 programSg) (hp : s.pc = 0x3010#64)
    (l : Fin 4) (tree : Nat) (al : a%8 = 0) (lo : 0x60000 ≤ a)
    (hi : a+(book l).length ≤ MEMORY_BYTES) (reg : s.getReg .x3 = W a)
    (h : DataAt (book l) a s) :
    let d := plan l tree
    ∃ t, Steps im s (8+costSg l) (8+costSg l) t ∧ t.pc = 0x3090#64 ∧ RegsPreserved clobSg s t ∧
      MemEqOutside [(0x40000,d.rowEnd)] s t ∧ LinearRows d t ∧ Zeroed d t ∧
      t.getReg .x6 = W (d.bucket 1) ∧ t.getReg .x7 = W d.clearEnd ∧ t.getReg .x30 = W (mTop l) := by
  have pre : CodeAt im 0x3010 beginCode := by
    have e := CodeAt.sub hc 0 8 (by decide)
    rwa [show (programSg.drop 0).take 8 = beginCode by decide, BitVec.add_zero] at e
  obtain ⟨u,ru,pu,gu,mu,addr,count,inc,dst,x,y,z,data'⟩ := begin_run pre hp l al hi reg h
  have tail : CodeAt im 0x3030 codeSg := by
    have e := CodeAt.sub hc 8 24 (by decide)
    rwa [show (programSg.drop 8).take 24 = codeSg by decide] at e
  have size : a+32+64*(bands l).length ≤ MEMORY_BYTES := by
    rw [book_length] at hi; omega
  have nonempty : (bands l).length ≠ 0 := by fin_cases l <;> decide
  obtain ⟨t,rt,pt,gt,out,f⟩ := outerSg tp tail l.isLt _ (checked _ l.isLt).1
    (by rw [if_neg nonempty]; exact pu.trans (by decide)) (by omega) (by omega) size addr count dst inc
    (by intro j hj; rw [mu]; exact data' j hj)
  have hcost : 13*(bands l).length + 13*(2*htN l - 1) = costSg l := by
    unfold costSg cost; omega
  rw [hcost] at rt
  refine ⟨t,ru.trans rt,pt,?_,?_,Written.linear out tree,?_,
    (gt _ (by decide)).trans x,(gt _ (by decide)).trans y,(gt _ (by decide)).trans z⟩
  · intro r hr
    exact (gt r (by revert hr; cases r <;> decide)).trans (gu r (by revert hr; cases r <;> decide))
  · intro p outside
    have u' := (plan l tree).bounds.2.2.2.1
    change 0x40000 + 128*htN l ≤ _ at u'
    rw [f p (by simp only [List.mem_singleton,forall_eq,stateAddr] at outside ⊢; omega), mu p]
  · intro j jl jh
    obtain ⟨_,_,_,zw,w2,_⟩ := out j jl jh
    rw [W,← bv_ofNat_add (stateAddr j) 24,← bv_ofNat_add (stateAddr j) 32]
    exact ⟨zw,w2⟩
theorem staged {d : WalkPlan} {ends : List (List Node)} (h : StagedEnds d s ends)
    (m : MemEqOutside [(0x40000,d.rowEnd)] s t) : StagedEnds d t ends := by
  have b := d.bounds
  refine ⟨h.size,?_⟩
  intro lf hl j hj
  have eq (n : Nat) (hn : n ≤ 16) :
      t.getMem (W (0xd4000+72*lf+24*j)+W n) = s.getMem (W (0xd4000+72*lf+24*j)+W n) := by
    apply m
    rw [W,← BitVec.ofNat_add,bv_ofNat_toNat_of_lt (by omega)]
    simp; omega
  obtain ⟨x,y,z⟩ := h.mem lf hl j hj
  have e := eq 0 (by decide)
  simp only [W,BitVec.add_zero] at e
  exact ⟨e.trans x,(eq 8 (by decide)).trans y,(eq 16 (by decide)).trans z⟩
end
section
open Survive
variable {im : Image} {pc : Word} {a tree : Nat} {s t : MachineState} {ends : List (List Node)}
def topCode : List (BitVec 32) := [
  0x00040937#32,0x00001b37#32,0x08700b93#32,0x00100413#32,
  0x04090493#32,0x00cb3423#32,0x020b3823#32,0x020b3c23#32]
def topProgram := program ++ (clearCode ++ topCode)
def d3 := (plan 3 0).toPlan
def ranges := [(0x1000,0x1060),(0x40000,0x50000),(0x700000,0xdad2a0)]
shrincs_block topBlock := symRun { noAlias := true } topCode 0x1000#64 8
theorem packet (hc : CodeAt im pc topCode) (hp : s.pc = pc) :
    ∃ t, Steps im s 8 8 t ∧ t.pc = pc+32 ∧ t.getReg .x2 = s.getReg .x2 ∧
      t.getReg .x8 = 1 ∧ t.getReg .x9 = W (stateAddr 1) ∧ t.getReg .x18 = 0x40000 ∧
      t.getReg .x22 = 0x1000 ∧ t.getReg .x23 = 135 ∧ t.getMem 0x1008 = s.getReg .x12 ∧
      t.getMem 0x1030 = 0 ∧ t.getMem 0x1038 = 0 ∧ MemEqOutside [(0x1000,0x1060)] s t := by
  refine ⟨_,symRun_reloc topBlock (by decide) hc s hp (by
    simp only [Result.obligs,topBlock.res,Oblig.all]),bv_reloc_pc0 pc 32,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,?_⟩
  intro p h
  have b : p.toNat < 0x1000 ∨ 0x1060 ≤ p.toNat := h _ (List.mem_cons_self ..)
  rw [SymState.toState_getMem,memEval_eq_of_ne]
  intro kv he
  simp only [topBlock.res,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl <;> intro eq <;> subst p <;> simp only [Addr.eval] at b <;> revert b <;> decide
structure Entered (s t : MachineState) (tree : Nat) (ends : List (List Node)) : Prop where
  sp : t.getReg .x2 = s.getReg .x2
  mem : MemEqOutside ranges s t
  root : t.getReg .x8 = 1
  row : t.getReg .x9 = W (stateAddr 1)
  base : t.getReg .x18 = 0x40000
  packet : t.getReg .x22 = 0x1000
  radix : t.getReg .x23 = 135
  word : t.getMem 0x1008 = W tree
  z6 : t.getMem 0x1030 = 0
  z7 : t.getMem 0x1038 = 0
  desc : Descriptors d3 t ends
  init : TreeAt d3 t (htShape 3) 1 (PSt.init (htShape 3))
theorem top_bounds : d3.bucket 1 = 0x98ec00 ∧ d3.top.clearEnd = 0xdad288 ∧
    cost 3 = 10842 ∧ (book 3).length = 864 := ⟨rfl,rfl,rfl,rfl⟩
theorem top_entry (hc : CodeAt im pc topProgram) (hp : s.pc = pc)
    (al : a%8 = 0) (lo : 0x60000 ≤ a) (hi : a+(book 3).length ≤ MEMORY_BYTES)
    (reg : s.getReg .x3 = W a) (h : DataAt (book 3) a s)
    (word : s.getReg .x12 = W tree) (e : StagedEnds d3.top s ends) :
    ∃ t, Steps im s 1630429 1630429 t ∧ t.pc = pc+172 ∧ Entered s t tree ends := by
  have pre : CodeAt im pc program := by
    have q := CodeAt.sub hc 0 32 (by decide)
    rwa [show pc+BitVec.ofNat 64 (4*0) = pc from BitVec.add_zero _] at q
  have clear : CodeAt im (pc+128) clearCode := CodeAt.sub hc 32 3 (by decide)
  have last : CodeAt im (pc+140) topCode := CodeAt.sub hc 35 8 (by decide)
  obtain ⟨u,ru,pu,gu,mu,rows,empty,x,y,_⟩ := prepare pre hp 3 0 al lo hi reg h
  have desc := rows.descriptors (staged e mu)
  obtain ⟨start,stop,cost',_⟩ := top_bounds
  change u.getReg .x6 = W (d3.bucket 1) at x
  change u.getReg .x7 = W d3.top.clearEnd at y
  rw [start] at x
  rw [stop] at y
  obtain ⟨v,rv,pv,_,gv,zero,mv⟩ := clear_run clear 539857 (by decide) 0x98ec00 0xdad288
    (by decide) (by decide) (by decide) u pu x y
  obtain ⟨t,rt,pt,sp,root,row,base,hash,rad,tw,z6,z7,mt⟩ :=
    packet last (pv.trans (BitVec.add_assoc pc 128 12))
  have same (j : Nat) (jl : 0x40000 ≤ j) (jh : j < 0x100000) : t.getMem (W j) = u.getMem (W j) := by
    rw [mt,mv] <;> rw [W,bv_ofNat_toNat_of_lt (by omega)] <;> simp <;> omega
  have addr (i o : Nat) (ih : i < 2*(plan 3 0).width) (oh : o < 64) :
      t.getMem (W (stateAddr i+o)) = u.getMem (W (stateAddr i+o)) := by
    have := (plan 3 0).bounds
    apply same <;> unfold stateAddr <;> omega
  have frame : RowFrame (plan 3 0) u t :=
    ⟨fun i ih o oh _ => addr i o ih oh,fun j jl jh => same _ (by omega) jh⟩
  have desc' := frame.descriptors desc
  change Steps im s (8+cost 3) (8+cost 3) u at ru
  rw [cost'] at ru
  refine ⟨t,(ru.trans rv).trans rt,pt.trans (BitVec.add_assoc pc 140 32),
    ⟨sp.trans ((gv _ (by decide)).trans (gu _ (by decide))),?_,root,row,base,hash,rad,
      tw.trans ((gv _ (by decide)).trans ((gu _ (by decide)).trans word)),z6,z7,desc',?_⟩⟩
  · intro p outside
    change MemEqOutside [(0x40000,0x50000)] s u at mu
    simp only [ranges,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at outside
    rw [mt,mv,mu] <;> simp <;> omega
  · apply WalkPlan.init_tree (plan_valid 3 0) _ _ desc'.1
    · intro i il ih
      change t.getMem (W (stateAddr i+24)) = 0 ∧ t.getMem (W (stateAddr i+32)) = 0
      rw [addr i 24 ih (by decide),addr i 32 ih (by decide)]
      exact empty i il ih
    · change ∀ j < (d3.top.clearEnd-d3.bucket 1)/8, t.getMem (W (d3.bucket 1+8*j)) = 0
      rw [start,stop]
      intro j hj
      change j < 539857 at hj
      rw [mt,zero j hj]
      rw [W,bv_ofNat_toNat_of_lt (by omega)]; simp; omega
end
end ShrincsGolfCandidate.S2769.Machine.Sr.Packed.Setup

namespace ShrincsGolfCandidate.S2769.Machine.Sr.TopE
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs Packed.Setup

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

/-- After entry, clearing and the walk's fixed 512 cycles. Both handlers
receive credit for the prefix of each child that the walk has filled. -/
def topBudget := 174352409

theorem room3 : (htShape 3).hard = 111744 ∧
    1630455 + (topBudget+512) + 130*111744 = SFit.lists 3 := ⟨Bud.hard_vals.2.2.2.1,rfl⟩

structure Handlers (im : Image) (fill : Word) (s : MachineState) (tree : Nat)
    (ends : List (List Node)) (m n : Nat) (l r : Tr)
    (done : MachineState → Option (VT × VT) → Prop) : Prop where
  accept : ∀ v u h p q, Entered s v tree ends → Top.LazyReady fill d3 ends m n l r v u h →
    h.q = p::q → (h.l.twins || h.r.twins) = false →
    ∃ t j k, Steps im u j k t ∧ k+192*(tot h.l+tot h.r) ≤ topBudget ∧
      done t (some (h.l.pick p.1,h.r.pick p.2))
  batch : ∀ v u h, Entered s v tree ends → Top.LazyReady fill d3 ends m n l r v u h →
    (h.q = [] ∨ (h.l.twins || h.r.twins) = true) →
    Amt im u (Top.fallback (htCtx 3 tree ends) m l r h) (topBudget-192*(tot h.l+tot h.r))
      fun t z _ calls => done t z ∧ calls + tot h.l + tot h.r ≤ l.hardAt+r.hardAt

/-- Yukon R-s: the handlers with their budget `B` as a parameter (the signer runs with `topBudget-4`). -/
structure HandlersB (B : Nat) (im : Image) (fill : Word) (s : MachineState) (tree : Nat)
    (ends : List (List Node)) (m n : Nat) (l r : Tr)
    (done : MachineState → Option (VT × VT) → Prop) : Prop where
  accept : ∀ v u h p q, Entered s v tree ends → Top.LazyReady fill d3 ends m n l r v u h →
    h.q = p::q → (h.l.twins || h.r.twins) = false →
    ∃ t j k, Steps im u j k t ∧ k+192*(tot h.l+tot h.r) ≤ B ∧
      done t (some (h.l.pick p.1,h.r.pick p.2))
  batch : ∀ v u h, Entered s v tree ends → Top.LazyReady fill d3 ends m n l r v u h →
    (h.q = [] ∨ (h.l.twins || h.r.twins) = true) →
    Amt im u (Top.fallback (htCtx 3 tree ends) m l r h) (B-192*(tot h.l+tot h.r))
      fun t z _ calls => done t z ∧ calls + tot h.l + tot h.r ≤ l.hardAt+r.hardAt

/-- Yukon R-s: `ms_core` from any prefix run of `P` steps that reaches the walk entered. -/
theorem ms_core_gen {im : Image} {fill : Word} {s : MachineState} {tree m n P B : Nat}
    {ends : List (List Node)} {l r : Tr} {done : MachineState → Option (VT × VT) → Prop}
    (walk : CodeAt im fill Packed.walkBody) (back : Packed.LoopBack im fill)
    (sp : 0xf91000 ≤ (s.getReg .x2).toNat)
    (pre : ∃ v, Steps im s P P v ∧ v.pc = fill ∧ Entered s v tree ends)
    (shape : htShape 3 = .join m n l r) (room : 192*(l.hardAt+r.hardAt) ≤ B)
    (exits : HandlersB B im fill s tree ends m n l r done) :
    Amt im s (searchP (htCtx 3 tree ends) (htShape 3) (htHeight 3)) (P+(B+512))
      fun t z _ calls => done t z ∧ calls ≤ l.hardAt+r.hardAt := by
  obtain ⟨v,prefixRun,pv,init⟩ := pre
  have input := init.init
  rw [shape] at input
  refine Amt.steps prefixRun le_rfl le_rfl ?_
  exact Top.top_spec_tree tree (d := d3) walk back shape (plan_valid 3 0) init.desc pv init.root init.row init.base
    init.packet init.radix (by rw [init.sp]; exact sp) init.word init.z6 init.z7 input room done
    (fun u b p q => exits.accept v u b p q init) (fun u b => exits.batch v u b init)

theorem top_sim {im : Image} {s : MachineState} {tree m n : Nat} {ends : List (List Node)}
    {l r : Tr} {done : MachineState → Option (VT × VT) → Prop}
    {tr : Tr} (hard : tr.hard = 111744) (shape : tr = .join m n l r)
    (run : Amt im s (searchP (htCtx 3 tree ends) tr (htHeight 3)) (1630455+(topBudget+512))
      fun t z _ calls => done t z ∧ calls ≤ l.hardAt+r.hardAt) :
    SimRun im s (searchP (htCtx 3 tree ends) tr (htHeight 3)) (SFit.lists 3)
      fun t z c => done t z ∧ (∀ p, z = some p → FitPair tr p) ∧
        c.blocks ≤ 111744 ∧ c.cycles ≤ SFit.lists 3 := by
  have bound : l.hardAt+r.hardAt = 111744 := by
    have := hard
    rw [shape] at this
    exact this
  have sim := SimRun.inv run (fit_search (htCtx 3 tree ends) (fun _ _ _ => rfl) tr (htHeight 3))
  have bill := room3.2
  refine sim.conseq (by omega) ?_
  rintro t y c ⟨⟨k,le,_,cyc,res,blocks⟩,fit⟩ _
  rw [bound] at blocks
  unfold ORACLE_QUERY_RISCV_CYCLES at cyc
  exact ⟨res,fit,blocks,by omega⟩

end ShrincsGolfCandidate.S2769.Machine.Sr.TopE

namespace ShrincsGolfCandidate.S2769.Machine.Sr.TopE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Machine.Img (ADDR_L3_HEAP ADDR_HT_HEAP)
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Machine.Sr.Wk ShrincsGolfCandidate.S2769.Machine.Sr.Top
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

end ShrincsGolfCandidate.S2769.Machine.Sr.TopE
