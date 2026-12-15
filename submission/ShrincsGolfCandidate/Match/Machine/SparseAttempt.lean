import ShrincsGolfCandidate.Match.Machine.SparseRetry
import ShrincsGolfCandidate.Match.Machine.HtOpenProof
import ShrincsGolfCandidate.Match.Machine.SignTopInv

set_option Elab.async false

/-! # `ht_sign` attempt with the retry cache under the Hybrid VM (PR 898 port, unit HT-3, part B)

898's `SparseTree.lean` sections `Retry.Descend`, `Publish`, `Resume`, `Return`, `Lookup` (lines 1488..3684) on HTA's
cold `HtSign*` / `HtOpenProof` statements. Text converted by `tools/p99b_cold.py`, then `SimRun signImage` -> `HybRun`:
HTA's `GuestRun` results enter through `Retry.H.of_guest` (a `GuestRun` is a `HybRun` with `Cost c K B`), straight cold
steps through `Retry.H.hdone` / `Retry.H.hrun` (`29 k` host steps, `30 k` host cycles: `Retry.H.cost_hst`).
Own-cycle constants of 898 that count guest instructions are multiplied by 30. -/

/-! ### The shared search continuation of the sparse signer -/

namespace ShrincsGolfCandidate.S2769.Machine.Retry.Descend
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open HtS FtsOwn
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

open ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Machine
variable {s t : MachineState} {seed : BitVec 128} {gd : GoodDigest} {t3 : Scheme.Top}
variable {F n l : Nat} {cache : PrefixCache} {up : Node}

/-- Neither a cache hit nor a fresh search can overwrite a committed record,
a failure marker or the tag used by the shared search continuation. -/
def Protected (r : Nat × Nat) : Prop :=
  Commit.Disjoint r ∧ Free r ∧ (r.2 ≤ 0x740300 ∨ 0x740408 ≤ r.1)

theorem fresh_safe (hl : l < 3) (hF : Fr F) (lo : 0xfcfb00+304 ≤ F) :
    ∀ r ∈ TR.freshR l F, Protected r := by
  obtain ⟨al,ah,_⟩ := TreeT.Live.bounds hl
  have hi := hF.hi
  have ro : RO_MS = 0xffe7f0 := rfl
  simp only [TR.freshR,TR.finishR,uMem,List.cons_append,List.nil_append,ADDR_UB,MS_STATE,RETRY_END]
  crng
  unfold Protected Commit.Disjoint Free
  simp only
  omega

theorem offer_safe (hF : Fr F) (lo : 0xfcfb00+304 ≤ F) (p : HTPos) :
    ∀ r ∈ Offer.offerR F p.uLog, Protected r := by
  have hi := hF.hi
  have ro : RO_MS = 0xffe7f0 := rfl
  obtain ⟨_,_,_,a,b,_⟩ := pos_nums p (l := 0) (by decide)
  unfold pEnd at b
  unfold Offer.offerR
  crng
  unfold Protected Commit.Disjoint Free slotA mnodeA ADDR_UB MS_STATE
  simp only
  omega

theorem preserved {rs : List (Nat × Nat)} (env : Env s seed t3 gd)
    (h : Commit.Stage s n l cache) (tag : cell s 0x740400 = W l)
    (m : MemEqOutside rs s t) (safe : ∀ r ∈ rs, Protected r) :
    Env t seed t3 gd ∧ Commit.Stage t n l cache ∧ cell t 0x740400 = W l :=
  ⟨env.frame m (fun r hr => (safe r hr).2.1), h.frame m (fun r hr => (safe r hr).1),
    (mem_nat m (by decide) fun r hr => by have := (safe r hr).2.2; omega).trans tag⟩

def Stopped (s : MachineState) (p : HTPos) (n l : Nat) (cache : PrefixCache) : Prop :=
  s.pc = hsP 243 ∧ s.getReg .x10 = 0#64 ∧ PrefixAt s (n+1) (cache.mark p l)


theorem fail {rs : List (Nat × Nat)} {u : MachineState}
    (hl : l < 4) (hp : u.pc = hsP 122)
    (env : Env u seed t3 gd) (stage : Commit.Stage u n l cache) (tag : Tagged u l)
    (r : RegsPreserved allClob s u) (m : MemEqOutside rs s u) :
    ∃ t k, k ≤ 22 ∧ ColdSteps u k k t ∧ RegsPreserved allClob s t ∧
      MemEqOutside (rs ++ Failure.changes) s t ∧ Stopped t gd.pos n l cache := by
  obtain ⟨t,k,hk,z,pt,x10,r',m',hc⟩ := Failure.mark_run stage hl hp env.gd tag
  refine ⟨t,k,hk,z,?_,?_,pt,x10,hc⟩
  · exact r.trans r' (fun _ x => x) (by decide)
  · intro y hy
    exact (m' y (fun a ha => hy a (List.mem_append_right _ ha))).trans
      (m y (fun a ha => hy a (List.mem_append_left _ ha)))

section
-- Keep the oracle computation abstract during elaboration of the range proof.
attribute [local irreducible] PathInv

/-- The guarded F search either marks this position or leaves the word
for opening layer zero and transfers control to the reopening driver. -/
theorem offer {KB BB : Nat} (bg : Offer.ColdBgsSpec KB BB) (hF : Fr F) (lo : 0xfcfb00+304 ≤ F) (hp : s.pc = offerPC)
    (env : Env s seed t3 gd) (lr : LR s F 0 0 (topH 0) gd.pos)
    (x8 : s.getReg .x8 = W (auth0Strip 0 up).2)
    (stage : Commit.Stage s n 0 cache) (tag : Tagged s 0) :
    HybRun s (ftsOfferU (againU fullUP) seed gd up) (KB + 2000 + 29*22)
      (fun t o c => RegsPreserved allClob s t ∧ Cost c (KB + 2000 + 30*22) (BB + 1) ∧
        match o with
        | none => MemEqOutside (Offer.offerR F gd.pos.uLog ++ Failure.changes) s t ∧
          Stopped t gd.pos n 0 cache
        | some (f,ds) => MemEqOutside (Offer.offerR F gd.pos.uLog) s t ∧
          t.pc = Reopen.entry 0 ∧ FtsInMem t gd f ∧ Got t 0 0 ds ∧ SgTop.FtsFine gd.pos.uLog f) := by
  have run := Retry.H.of_guest ((Offer.offer_run (up := up) Reopen.installedOffer bg hF hp env lr x8).inv
    (@SgTop.ftsFineU seed gd up))
  rw [← bind_pure (ftsOfferU (againU fullUP) seed gd up)]
  refine HybRun.bind_flat run ?_
  rintro u o c ⟨⟨⟨r,m,out⟩,fine⟩,cost⟩ _
  obtain ⟨e,h,tg⟩ := preserved env stage tag m (offer_safe hF lo gd.pos)
  rcases o with _ | ⟨f,ds⟩
  · obtain ⟨t,k,hk,z,rt,mt,done⟩ := fail (by decide) out e h tg r m
    exact Retry.H.hdone z (fun c0 h0 => ⟨rt,cost_mono (cost_add cost (Retry.H.cost_hst h0)) (by omega) le_rfl,mt,done⟩) (by omega)
  obtain ⟨pu,hf,d⟩ := out
  obtain ⟨t,z,pt,_,_,rt,mt⟩ := route (by decide) pu tg
  have eq : MemEqOutside [] u t := fun y _ => mt y
  exact Retry.H.hdone z (fun c0 h0 => ⟨r.trans rt (fun _ x => x) (by decide),
    cost_mono (cost_add cost (Retry.H.cost_hst h0)) (by omega) le_rfl,fun y hy => (mt y).trans (m y hy),pt,
    Offer.saved hF hf (fun a _ => mt a), ⟨(mt _).trans d.ctr,
      wdigs_frame eq d.wd (by decide) (by simp),d.lt⟩,fine f ds rfl⟩) (by omega)

theorem existing {p : HTPos} {w : Selected} (hl : l < 3)
    (stage : Commit.Stage t n (l+1) cache)
    (hit : cache.wins.lookup (l,htTree l p.nat) = some w) :
    ∃ i, i < n ∧ WinAt t l i (htTree l p.nat) w := by
  have look := stage.saved.lookup hl (TR.tree_lt p l)
  have size := (stage.saved.win l hl).2.1
  have len := stage.rest l (Nat.lt_succ_self _)
  have bound := stage.bound
  unfold REJ_CAP at bound
  rw [hit,size,bv_ofNat_toNat_of_lt (by omega)] at look
  cases h : scan t (recordAt l) (W (htTree l p.nat)) (wins l cache.wins).length with
  | none => rw [h] at look; contradiction
  | some i =>
    rw [h] at look
    exact ⟨i,lt_of_lt_of_le (Probe.index_lt h) len,look⟩

def Won (t : MachineState) (p : HTPos) (n l : Nat) (cache : PrefixCache)
    (w : Selected) (xs : Active) (c : PrefixCache) : Prop :=
  ActiveAt t l xs ∧ Commit.Stage t n (l+1) cache ∧ Tagged t (l+1) ∧
  match cache.wins.lookup (l,htTree l p.nat) with
  | some old => t.pc = Hit.pc + 52#64 ∧ w = old ∧ c = cache ∧
    ∃ i, i < n ∧ WinAt t l i (htTree l p.nat) w
  | none => t.pc = hsP 210 ∧ t.getReg .x5 = 0x740000#64 ∧ t.getReg .x6 = W (l+1) ∧
    PairAt t ADDR_HT_HEAP (htShape l) w.pair ∧ WDigs t w.word (htL (l+1)) ∧
    WotsOK (l+1) w.word ∧ c = {cache with wins := ((l,htTree l p.nat),w) :: cache.wins}

/-- A fresh failure marks the receiving layer. A successful fresh search
returns its pair and digits for commit, a hit retains the original record. -/
theorem tree {H : Nat} (hF : Fr F) (lo : 0xfcfb00+304 ≤ F) (hl : l < 3)
    (env : Env s seed t3 gd) (stage : Commit.Stage s n (l+1) cache) (tag : Tagged s (l+1))
    (ready : Hit.Ready s gd.pos F l H up cache) :
    HybRun s (signTreeS (againU fullUP) seed gd.pos l up cache)
      (Hit.own l + 29*22)
      (fun t o c => RegsPreserved allClob s t ∧ Cost c (Hit.own l + 30*22) (Hit.blocks l) ∧
        match o with
        | none => MemEqOutside (TR.freshR l F ++ Failure.changes) s t ∧
          Stopped t gd.pos n (l+1) cache
        | some (w,xs,c') => MemEqOutside (TR.freshR l F) s t ∧ Won t gd.pos n l cache w xs c') := by
  have run := Retry.H.of_guest (Hit.signTree_run Reopen.installedHit Reopen.installedFresh activeLeaf
    coldTreeU hF hl env ready)
  rw [← bind_pure (signTreeS (againU fullUP) seed gd.pos l up cache)]
  refine HybRun.bind_flat run ?_
  rintro u o c ⟨⟨r,m,out⟩,cost⟩ _
  obtain ⟨e,h,tg⟩ := preserved env stage tag m (fresh_safe hl hF lo)
  unfold Hit.ResultAt at out
  cases hit : cache.wins.lookup (l,htTree l gd.pos.nat) with
  | some old =>
    rw [hit] at out
    obtain ⟨pu,xs,rfl,active⟩ := out
    refine Retry.H.hdone (PSteps.refl u) (fun c0 h0 => ⟨r,cost_mono (cost_add cost (Retry.H.cost_hst h0)) (by omega) le_rfl,
      m,active,h,tg,?_⟩) (by omega)
    rw [hit]
    exact ⟨pu,rfl,rfl,existing hl h hit⟩
  | none =>
    rw [hit] at out
    rcases o with _ | ⟨w,xs,c'⟩
    · obtain ⟨t,k,hk,z,rt,mt,done⟩ := fail (by omega) out.1 e h tg r m
      exact Retry.H.hdone z (fun c0 h0 => ⟨rt,cost_mono (cost_add cost (Retry.H.cost_hst h0)) (by omega) le_rfl,mt,done⟩) (by omega)
    obtain ⟨pu,act,q,wd,ok,_,hc⟩ := out
    obtain ⟨t,z,pt,a,b,rt,mt⟩ := route (by omega) pu tg
    have eq : MemEqOutside [] u t := fun y _ => mt y
    refine Retry.H.hdone z (fun c0 h0 => ⟨r.trans rt (fun _ x => x) (by decide),
      cost_mono (cost_add cost (Retry.H.cost_hst h0)) (by omega) le_rfl,fun y hy => (mt y).trans (m y hy),
      TreeT.Live.preserve hl act (fun y _ _ => mt y),h.frame eq (by simp),(mt _).trans tg,?_⟩) (by omega)
    rw [hit]
    refine ⟨pt,a,b,?_,wdigs_frame eq wd (by interval_cases l <;> decide) (by simp),ok,hc⟩
    exact pair_frame (H := 0x100000) (by omega) (by interval_cases l <;> decide) q eq (by simp)
end
end ShrincsGolfCandidate.S2769.Machine.Retry.Descend
/-! ### Publishing a selected heap and rejoining the hit path -/

namespace ShrincsGolfCandidate.S2769.Machine.Retry.Publish
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open HtS FtsOwn
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

variable {s t : MachineState} {p : HTPos} {F n l i tree : Nat} {cache : PrefixCache}
variable {w : Selected} {xs : Active}

section

theorem prepare (hl : l < 3) (hF : Fr F) (hp : s.pc = hsP 210) (sp : s.getReg .x2 = W F)
    (x5 : s.getReg .x5 = 0x740000#64) (x6 : s.getReg .x6 = W (l+1))
    (count : cell s (Commit.counter l) = W i) (key : cell s (F+192) = W tree) :
    ∃ t, ColdSteps s 17 20 t ∧ Inputs t l i tree ∧
      RegsPreserved callerClob s t ∧ ∀ y, t.getMem y = s.getMem y := by
  have z := symRun_cold_sound jump installed.jump s hp trivial
  have jp : (jump.res.toState s).pc = pc 0 := rfl
  have sub : W (l+1) + 18446744073709551615#64 = W l := by
    rw [W,BitVec.ofNat_add,BitVec.add_assoc,show BitVec.ofNat 64 1 + 18446744073709551615#64 = 0#64 from rfl,BitVec.add_zero]
  have addr : W l <<< 3 + 0x740000#64 = W (Commit.counter l) := by
    rw [W,shl_nat,bv_ofNat_add]; unfold Commit.counter; congr 1; omega
  have mult : W 0x21000 * W i + 0x800000#64 = W (base i) := by
    rw [W,bv_ofNat_mul,bv_ofNat_add]; unfold base; congr 1; omega
  have recEq : W 0x21000 * W i + 0x820000#64 + (W l <<< 8) = W (recordAt l i) := by
    unfold W; rw [shl_nat,bv_ofNat_mul,bv_ofNat_add,bv_ofNat_add]; unfold recordAt base; congr 1; omega
  have top := hF.num
  have al := hF.f8
  unfold cell W at count key
  refine ⟨_,z.trans (symRun_cold_sound init (CodeAt.sub installed.body 0 16 (by decide)) _ jp ?_),
    ⟨rfl,?_,rfl,?_,?_,?_,rfl,?_,?_⟩,?_,fun _ => rfl⟩
  all_goals try cev [init.res,jump.res,sp,x5,x6,W,sub,HtS.sh3,addr,count,key,mult,recEq,
    show (8#64 : Word).toNat % 64 = 8 from rfl,Nat.add_zero]
  · exact ⟨accS0 (by omega) (by omega) (.inr (by unfold VM_HI; omega)),
      accS0 (by unfold Commit.counter; omega) (by unfold Commit.counter; omega) (.inl (by unfold Commit.counter VM_LO; omega))⟩
  · have a : RegsPreserved callerClob s (jump.res.toState s) := SymState.regsPreserved rfl _ _
    have b : RegsPreserved callerClob (jump.res.toState s) (init.res.toState (jump.res.toState s)) := SymState.regsPreserved rfl _ _
    exact a.trans b (fun _ x => x) (fun _ x => x)

/-- Use the count of this layer as the slot. The tree key in the caller's
frame survives the winning re-read. No argument depends on a stale register. -/
theorem publish (hl : l < 3) (hF : Fr F) (hp : s.pc = hsP 210) (sp : s.getReg .x2 = W F)
    (x5 : s.getReg .x5 = 0x740000#64) (x6 : s.getReg .x6 = W (l+1))
    (stage : Commit.Stage s n (l+1) cache)
    (idx : i = (wins l cache.wins).length) (key : cell s (F+192) = W (htTree l p.nat))
    (q : PairAt s ADDR_HT_HEAP (htShape l) w.pair)
    (wd : WDigs s w.word (htL (l+1))) (ok : WotsOK (l+1) w.word) (act : ActiveAt s l xs) :
    ∃ t k j, k ≤ 41103 ∧ j ≤ 41106 ∧ ColdSteps s k j t ∧ t.pc = pc 30 ∧
      RegsPreserved callerClob s t ∧ MemEqOutside (Commit.ranges l i) s t ∧
      WinAt t l i (htTree l p.nat) w ∧ ActiveAt t l xs ∧
      Commit.Stage t n l {cache with wins := ((l,htTree l p.nat),w) :: cache.wins} := by
  have count : cell s (Commit.counter l) = W i := by rw [idx]; exact (stage.saved.win l hl).2.1
  obtain ⟨u,z,a,r,m⟩ := prepare hl hF hp sp x5 x6 count key
  obtain ⟨v,k,hk,y,args,x1,r',m'⟩ := invoke hl a
  have same : ∀ b, v.getMem b = s.getMem b := fun b => (m' b).trans (m b)
  have noWrite : MemEqOutside [] s v := fun b _ => same b
  have qv := pair_frame (l := l) (H := 0x100000) (by omega) (by interval_cases l <;> decide) q noWrite (by simp)
  have dv := wdigs_frame noWrite wd (by interval_cases l <;> decide) (by simp)
  obtain ⟨t,d,hd,x,⟨pt,rt,mt⟩,win,st⟩ := Commit.record hl (TR.tree_lt p l)
    (stage.frame noWrite (by simp)) idx args qv dv ok
  rw [x1,show pc 30 &&& ~~~1#64 = pc 30 from rfl] at pt
  have all : MemEqOutside (Commit.ranges l i) s t := fun b hb => (mt b hb).trans (same b)
  have rr := r.trans r' (c := callerClob) (fun _ x => x) (fun _ x => x)
  refine ⟨t,17+k+d,20+k+d,by omega,by omega,(z.trans y).trans x,pt,
    rr.trans rt (fun _ x => x) (fun _ x => x),all,win,TreeT.Live.preserve hl act ?_,st⟩
  intro b _ hi
  have := (TreeT.Live.bounds hl).2.1
  have := Commit.extent hl i
  apply all
  unfold Commit.ranges Commit.counter
  crng; unfold base at *; omega

/-- Join the hit and fresh paths. A hit makes no writes and a fresh win
publishes only its own slot. Both return with the selected heap and word. -/
theorem finish {c : PrefixCache} (hl : l < 3) (hF : Fr F)
    (sp : s.getReg .x2 = W F) (won : Descend.Won s p n l cache w xs c)
    (key : cache.wins.lookup (l,htTree l p.nat) = none →
      cell s (F+192) = W (htTree l p.nat)) :
    ∃ t k j i, k ≤ 41104 ∧ j ≤ 41107 ∧ i ≤ n ∧ ColdSteps s k j t ∧
      t.pc = 0x4e34#64 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside (Commit.ranges l i) s t ∧ WinAt t l i (htTree l p.nat) w ∧
      ActiveAt t l xs ∧ Commit.Stage t n l c ∧
      (cache.wins.lookup (l,htTree l p.nat) = none → i = (wins l cache.wins).length) ∧
      (cache.wins.lookup (l,htTree l p.nat) ≠ none → ∀ y, t.getMem y = s.getMem y) := by
  obtain ⟨act,h,_,out⟩ := won
  cases e : cache.wins.lookup (l,htTree l p.nat) with
  | none =>
    rw [e] at out
    obtain ⟨hp,x5,x6,q,wd,ok,rfl⟩ := out
    obtain ⟨u,k,j,hk,hj,z,pu,r,m,win,active,st⟩ := publish hl hF hp sp x5 x6 h rfl (key e) q wd ok act
    have y := symRun_cold_sound resume installed.resume _ pu trivial
    have r' : RegsPreserved callerClob u (resume.res.toState u) := SymState.regsPreserved rfl _ _
    have eq : MemEqOutside [] u (resume.res.toState u) := fun _ _ => rfl
    exact ⟨_,k+1,j+1,_,by omega,by omega,h.rest l (by omega),z.trans y,rfl,
      r.trans r' (fun _ x => x) (fun _ x => x),fun a ha => m a ha,
      Commit.keepWin hl ((h.rest l (by omega)).trans h.bound) eq (by simp) win,
      TreeT.Live.preserve hl active (fun _ _ _ => rfl),st.frame eq (by simp),
      fun _ => rfl,by simp⟩
  | some old =>
    rw [e] at out
    obtain ⟨hp,_,rfl,i,hi,win⟩ := out
    obtain ⟨t,z,pt,r,m,st⟩ := Commit.hit_next hp h
    have eq : MemEqOutside [] s t := fun a _ => m a
    exact ⟨t,3,3,i,by decide,by decide,by omega,z,pt,r.mono (by decide),fun a _ => m a,
      Commit.keepWin hl (le_trans (Nat.le_of_lt hi) h.bound) eq (by simp) win,
      TreeT.Live.preserve hl act (fun a _ _ => m a),st,by simp,fun _ => m⟩
end
end ShrincsGolfCandidate.S2769.Machine.Retry.Publish
namespace ShrincsGolfCandidate.S2769.Machine.Retry.Descend
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open HtS FtsOwn
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

open ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Machine
variable {s t : MachineState} {seed : BitVec 128} {gd : GoodDigest} {t3 : Scheme.Top}
variable {F n l : Nat} {cache : PrefixCache} {up : Node}

section

/-- A lower layer, including publication. The selected slot and active trace
are available for reopening, and a cache hit makes no writes to the records. -/
theorem layer {H : Nat} (hF : Fr F) (lo : 0xfcfb00+304 ≤ F) (hl : l < 3)
    (env : Env s seed t3 gd) (stage : Commit.Stage s n (l+1) cache) (tag : Tagged s (l+1))
    (ready : Hit.Ready s gd.pos F l H up cache) :
    HybRun s (signTreeS (againU fullUP) seed gd.pos l up cache)
      (Hit.own l + 29*22 + 29*41104)
      (fun t o c => RegsPreserved allClob s t ∧ Cost c (Hit.own l + 30*41129) (Hit.blocks l) ∧
        match o with
        | none => MemEqOutside (TR.freshR l F ++ Failure.changes) s t ∧ Stopped t gd.pos n (l+1) cache
        | some (w,xs,c') => t.pc = 0x4e34#64 ∧ Commit.Stage t n l c' ∧ ActiveAt t l xs ∧
           (∀ ds, SgTop.Fine t3 gd.pos l (openLayer gd.pos l w xs ds)) ∧
           (∀ old, cache.wins.lookup (l,htTree l gd.pos.nat) = some old → w = old) ∧
           ∃ i, i ≤ n ∧ WinAt t l i (htTree l gd.pos.nat) w ∧
             MemEqOutside (TR.freshR l F ++ Commit.ranges l i) s t ∧
             (cache.wins.lookup (l,htTree l gd.pos.nat) = none → i = (wins l cache.wins).length) ∧
             (cache.wins.lookup (l,htTree l gd.pos.nat) ≠ none → MemEqOutside (TR.freshR l F) s t)) := by
  have run := Retry.H.inv (tree hF lo hl env stage tag ready) (SgTop.layerFineU t3 seed gd.pos l up cache hl)
  rw [← bind_pure (signTreeS (againU fullUP) seed gd.pos l up cache)]
  refine HybRun.bind_flat run ?_
  rintro u o c ⟨⟨r,cost,out⟩,fine⟩ _
  rcases o with _ | ⟨w,xs,c'⟩
  · exact Retry.H.hdone (PSteps.refl u) (fun c0 h0 => ⟨r,cost_mono (cost_add cost (Retry.H.cost_hst h0)) (by omega) le_rfl,out⟩) (by omega)
  obtain ⟨m,win⟩ := out
  have earlier : ∀ old, cache.wins.lookup (l,htTree l gd.pos.nat) = some old → w = old := by
    intro old found
    have result := win.2.2.2
    rw [found] at result
    exact result.2.1
  have sp : u.getReg .x2 = W F := by
    rw [r _ (by decide)]
    unfold Hit.Ready at ready; split at ready
    · exact ready.2.x2
    · exact ready.2.1.x2
  have target : cache.wins.lookup (l,htTree l gd.pos.nat) = none → cell u (F+192) = W (htTree l gd.pos.nat) := by
    intro e
    unfold Hit.Ready at ready; rw [e] at ready
    have := hF.num
    have a := TreeT.Live.bounds hl
    apply Eq.trans _ ready.2.2.1.tree
    apply mem_nat m (by omega)
    simp only [TR.freshR,TR.finishR,uMem,List.cons_append,List.nil_append,ADDR_UB,MS_STATE,RETRY_END]
    crng; omega
  obtain ⟨t,k,j,i,hk,hj,hi,z,pt,rt,mt,w',act,st,idx,eq⟩ := Publish.finish hl hF sp win target
  refine Retry.H.hdone z (fun c0 h0 => ⟨r.trans rt (fun _ x => x) (by decide),
    cost_mono (cost_add cost (Retry.H.cost_hst h0)) (by omega) le_rfl,pt,st,act,
    fine w xs c' rfl w'.pair.1,earlier,i,hi,w',?_,idx,?_⟩) (by omega)
  · intro y hy; exact (mt y (fun a ha => hy a (List.mem_append_right _ ha))).trans (m y (fun a ha => hy a (List.mem_append_left _ ha)))
  · exact fun hit y hy => (eq hit y).trans (m y hy)
end

/-- The selected record supplies this layer's heap and the next layer's digits.
The descriptor's digit pointer refers to the previous selection (F for zero). -/
structure Stored (s : MachineState) (p : HTPos) (t3 : Scheme.Top) (l i a : Nat)
    (w : Selected) (xs : Active) : Prop where
  bound : i ≤ REJ_CAP
  win : WinAt s l i (htTree l p.nat) w
  saved : Reopen.Saved s p l (heap l i) a
  active : ActiveAt s l xs
  carry : W2At s (ADDR_CARRY + W (16*(l+1))) (auth0Strip l (sibling p l w.pair)).1
  fine : ∀ ds, SgTop.Fine t3 p l (openLayer p l w xs ds)

theorem Stored.pending {p : HTPos} {i a : Nat} {w : Selected} {xs : Active} {ds : List Nat}
    (h : Stored s p t3 l i a w xs) (hl : l < 3) (di : Deferred.Digits s a l ds) :
    Reopen.Pending s p l w xs ds (heap l i) a ∧
    Deferred.Digits s (recordAt l i + 8) (l+1) w.word :=
  Reopen.selected hl h.bound h.win h.saved h.active di h.carry

/-- After F, consume the chosen records in reverse order of selection. The
four memory and range proofs are indexed by exactly the same output list. -/
theorem reopen {i0 i1 i2 : Nat} {w0 w1 w2 : Selected} {a0 a1 a2 : Active}
    {f : FtsOut} {ds : List Nat} (hF : Fr F) (lo : 0xfcfb00+304 ≤ F)
    (hp : s.pc = Reopen.entry 0) (sp : s.getReg .x2 = W F) (pt : PT s F (laySlot gd.pos 0))
    (env : Env s seed t3 gd) (cache : SparseCacheAt s t3)
    (h0 : Stored s gd.pos t3 0 i0 0x1260 w0 a0)
    (h1 : Stored s gd.pos t3 1 i1 (recordAt 0 i0 + 8) w1 a1)
    (h2 : Stored s gd.pos t3 2 i2 (recordAt 1 i1 + 8) w2 a2)
    (saved : Reopen.Saved s gd.pos 3 (topH 3) (recordAt 2 i2 + 8))
    (car : W2At s (ADDR_CARRY + W (16*(3+1))) (auth0Strip 3 (sibling gd.pos 3 t3.pair)).1)
    (fm : FtsInMem s gd f) (got : Got s 0 0 ds) :
    HybRun s (signTopM seed t3 gd.pos w2.word) Reopen.RTP_K (fun t o c =>
      t.pc = hsP 242 ∧ FtsInMem t gd f ∧
      (∀ l < 4, LayerInMem t gd.pos l (Reopen.layers gd.pos w0 w1 w2 a0 a1 a2 ds o l)) ∧
      (∀ l < 4, SgTop.Fine t3 gd.pos l (Reopen.layers gd.pos w0 w1 w2 a0 a1 a2 ds o l)) ∧
      RegsPreserved allClob s t ∧ MemEqOutside (Reopen.writes gd.pos 0 F) s t ∧ Cost c Reopen.RTP_K 154) := by
  obtain ⟨p0,d1⟩ := h0.pending (by decide) (Deferred.fromF got.wd got.lt)
  obtain ⟨p1,d2⟩ := h1.pending (by decide) d1
  obtain ⟨p2,_⟩ := h2.pending (by decide) d2
  have p3 := Reopen.crown h2.bound h2.win saved car
  have run := Retry.H.of_guest (Reopen.runToPack hF lo hp sp pt env cache fm p0 p1 p2 p3)
  have fine := SgTop.topFineU seed t3 gd.pos w2.word env.top.pair.1 cache.range
  refine (Retry.H.inv run fine).conseq le_rfl ?_
  rintro t o c ⟨⟨⟨pc,hf,layers,r,m⟩,cost⟩,top⟩ _
  refine ⟨pc,hf,layers,fun l hl => ?_,r,m,cost⟩
  interval_cases l
  · exact h0.fine ds
  · exact h1.fine w0.word
  · exact h2.fine w1.word
  · exact top

end ShrincsGolfCandidate.S2769.Machine.Retry.Descend
namespace ShrincsGolfCandidate.S2769.Machine.Retry.Resume
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open HtS FtsOwn
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

open ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Machine
variable {s t : MachineState} {seed : BitVec 128} {gd : GoodDigest} {t3 : Scheme.Top}
variable {F n l : Nat} {cache : PrefixCache} {up : Node}
section
theorem row {H : Nat} (hl : l < 3) (hp : s.pc = hsP 152) (h20 : s.getReg .x20 = W l)
    (key : cell s (Reopen.row l + 24) = W H) :
    ∃ t, ColdSteps s 5 5 t ∧ t.pc = 0x4fac#64 ∧ t.getReg .x5 = W H ∧
      RegsPreserved [Reg.x5,.x6] s t ∧ ∀ b, t.getMem b = s.getMem b := by
  have z := symRun_cold_sound linkAt installed.link s hp trivial
  have r : RegsPreserved [] s (linkAt.res.toState s) := SymState.regsPreserved rfl _ _
  have rt : RegsPreserved [Reg.x5,.x6] (linkAt.res.toState s)
    (rowAt.res.toState (linkAt.res.toState s)) := SymState.regsPreserved rfl _ _
  refine ⟨_,z.trans (symRun_cold_sound rowAt (CodeAt.sub installed.read 0 4 (by decide)) _ rfl ?_),
    rfl,?_,r.trans rt (by decide) (fun _ x => x),fun _ => rfl⟩
  · interval_cases l <;> cev [rowAt.res,linkAt.res,h20] <;> decide
  · interval_cases l <;> cev [rowAt.res,linkAt.res,h20] <;> exact key

theorem load {H : Nat} {nd : Node} (hp : s.pc = 0x4fac#64) (hn : n < 2048)
    (a : H % 8 = 0) (hi : H ≤ 0xde0000)
    (h5 : s.getReg .x5 = W H) (h23 : s.getReg .x23 = W n)
    (hm : NodeAt s (W H + W (32 * (n ^^^ 1))) nd) :
    ∃ t, ColdSteps s 7 7 t ∧ t.pc = hsP 75 ∧ NodeRegs t .x10 .x11 .x12 nd ∧
      RegsPreserved callerClob s t ∧ ∀ b, t.getMem b = s.getMem b := by
  have hx : n ^^^ 1 < 2048 := xor1_lt (k := 11) hn (by decide)
  obtain ⟨m0,m1,m2⟩ := hm
  simp only [W,bv_ofNat_add] at m0 m1 m2
  have e5 := shlN (a := n ^^^ 1) (k := 5) (by decide) (by omega)
  have e : (n ^^^ 1) * 2 ^ 5 = 32 * (n ^^^ 1) := by omega
  refine ⟨_,symRun_cold_sound loadAt (CodeAt.sub installed.read 4 7 (by decide)) _ hp ?_,rfl,⟨?_,?_,?_⟩,
    SymState.regsPreserved rfl _ _,fun _ => rfl⟩
  all_goals cev [loadAt.res,h5,h23,W,xor1N (show n < 2 ^ 16 by omega),sh5,e5,e,m0,m1,m2]
  generalize n ^^^ 1 = y at *
  exact ⟨accS0 (by omega) (by omega),accS0 (by omega) (by omega),accS0 (by omega) (by omega)⟩
end

/-- Recompute the leaf registers after either search path and divide the
sibling of the selected leaf directly from the persistent heap. -/
theorem descendTo (dest : Word)
    (divStep : ∀ {t : MachineState} {nd : Node}, LR t F l l (topH l) gd.pos →
      Env t seed t3 gd → t.pc = hsP 75 → NodeRegs t .x10 .x11 .x12 nd → InMerkle nd →
      ∃ u k c, k ≤ 700 ∧ c ≤ 700 ∧ ColdSteps t k c u ∧ u.pc = dest ∧
        Sib u gd.pos F l nd ∧ u.getReg .x8 = W (auth0Strip l nd).2 ∧ RegsPreserved pClob t u ∧
        MemEqOutside [(0x10a0+16*l,0x10a0+16*l+16),(F+168,F+192)] t u)
    {i : Nat} {w : Selected} (hl : l < 3) (hF : Fr F)
    (hp : s.pc = 0x4e34#64) (sp : s.getReg .x2 = W F) (tag : Descend.Tagged s (l+1))
    (env : Env s seed t3 gd) (hi : i ≤ REJ_CAP)
    (win : WinAt s l i (htTree l gd.pos.nat) w)
    (ptr : cell s (Reopen.row l + 24) = W (heap l i)) :
    ∃ t k j, k ≤ 751 ∧ j ≤ 751 ∧ ColdSteps s k j t ∧
      t.pc = dest ∧ Descend.Tagged t l ∧
      Sib t gd.pos F l (sibling gd.pos l w.pair) ∧
      t.getReg .x8 = W (auth0Strip l (sibling gd.pos l w.pair)).2 ∧ RegsPreserved allClob s t ∧
      MemEqOutside [(0x740400,0x740408),(0x10a0+16*l,0x10a0+16*l+16),(F+168,F+192)] s t := by
  obtain ⟨u,z,pu,x20,tg,r,m⟩ := advance hl hp tag
  have e := env.frame m (by crng; unfold Free; decide)
  have w' := Commit.keepWin hl hi m (by crng; decide) win
  have p' : cell u (Reopen.row l + 24) = W (heap l i) :=
    (mem_nat m (by unfold Reopen.row; omega) (by unfold Reopen.row; crng; omega)).trans ptr
  obtain ⟨v,y,pv,lr,r1,m1⟩ := start_run (by omega) pu ((r _ (by decide)).trans sp) x20 e
  rw [if_neg (by omega)] at pv
  obtain ⟨a,x,pa,x5,r2,m2⟩ := row (H := heap l i) hl pv lr.x20 ((m1 _).trans p')
  have same : ∀ b, a.getMem b = u.getMem b := fun b => (m2 b).trans (m1 b)
  have w'' := Commit.keepWin hl hi (show MemEqOutside [] u a from fun b _ => same b) (by simp) w'
  have bound : heap l i % 8 = 0 ∧ heap l i ≤ 0xde0000 := by
    unfold heap base
    unfold REJ_CAP at hi
    split_ifs <;> omega
  obtain ⟨node,mer⟩ := sibling_at gd.pos (by omega) w''.pair
  have hn := (lfN_lt l (by omega) _ (pos_nums gd.pos (l := l) (by omega)).1).1
  have hlt : 2 * 2 ^ htHeight l ≤ 2048 := by interval_cases l <;> decide
  obtain ⟨b,yb,pb,nr,r3,m3⟩ := load pa (lt_of_lt_of_le hn hlt) bound.1 bound.2 x5
    ((r2 _ (by decide)).trans lr.x23) node
  have rb := r2.trans r3 (c := pClob) (by decide) (by decide)
  have lb : LR b F l l (topH l) gd.pos := by
    rw [topH,if_neg (by omega)]
    exact lr.keep rb
  have mb : ∀ d, b.getMem d = u.getMem d := fun d => (m3 d).trans (same d)
  obtain ⟨t,k,j,hk,hj,zc,pt,sib,x8,rc,mc⟩ := divStep lb (e.same mb) pb nr mer
  have rt := (r.trans r1 (c := allClob) (fun _ x => x) (fun _ x => x)).trans
    (rb.trans rc (c := pClob) (fun _ x => x) (fun _ x => x)) (c := allClob) (fun _ x => x) (by decide)
  have := hF.num
  refine ⟨t,_,_,?_,?_,(((z.trans y).trans x).trans yb).trans zc,pt,?_,sib,x8,rt,?_⟩
  · omega
  · omega
  · exact (mem_nat mc (by decide) (by crng; omega)).trans ((mb _).trans tg)
  · intro d hd
    crngat hd
    exact (mc d (by crng; omega)).trans ((mb d).trans (m d (by crng; omega)))

end ShrincsGolfCandidate.S2769.Machine.Retry.Resume
namespace ShrincsGolfCandidate.S2769.Machine.Retry.Return
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open HtS FtsOwn
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

open ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Machine
variable {s t : MachineState} {seed : BitVec 128} {gd : GoodDigest} {t3 : Scheme.Top}
variable {F n l : Nat} {cache : PrefixCache} {up : Node}

def onSuccess : List (BitVec 32) := [0x1dd0106f#32]
def onEntry : List (BitVec 32) := [0x4350106f#32]
structure ImageAt : Prop where
  screen : CodeAt signImage (hsP 27) onEntry
  pack : CodeAt signImage (hsP 242) onSuccess
  tail : CodeAt signImage 0x4fc8#64 CODE_SG_pack_tail

shrincs_block enterAt := symRun {} onEntry (hsP 27) 2
shrincs_block doneAt := symRun {} onSuccess (hsP 242) 2
shrincs_block callAt := symRun {} (CODE_SG_pack_tail.take 1) 0x4fc8#64 2
shrincs_block backAt := symRun {} (CODE_SG_pack_tail.drop 1 |>.take 2) 0x4fcc#64 4

section
variable (img : ImageAt)
include img

theorem enter (hp : s.pc = hsP 27) (hd : DigestInMem s gd)
    (hn : n ≤ REJ_CAP) (h : PrefixAt s n cache) :
    ∃ t k j, k ≤ 323 ∧ j ≤ 473 ∧ ColdSteps s k j t ∧
      RegsPreserved Screen.cl s t ∧ (∀ y, t.getMem y = s.getMem y) ∧
      Commit.Stage t n 3 cache ∧
      if cache.failed gd.pos then t.pc = hsP 243 ∧ t.getReg .x10 = 0#64
      else t.pc = hsP 28 ∧ t.getReg .x20 = 3#64 := by
  have z := symRun_cold_sound enterAt img.screen s hp trivial
  have eq : MemEqOutside [] s (enterAt.res.toState s) := fun _ _ => rfl
  have d : DigestInMem (enterAt.res.toState s) gd :=
    ⟨hd.pos,hd.leaf,hd.own0,hd.uLog,hd.leaves,hd.owners,hd.words⟩
  obtain ⟨t,k,j,hk,hj,y,r,m,a,b⟩ := Screen.screen_run rfl d hn (Commit.frame h eq (by simp))
  have rr : RegsPreserved [] s (enterAt.res.toState s) := SymState.regsPreserved rfl _ _
  exact ⟨t,1+k,1+j,by omega,by omega,z.trans y,rr.trans r (by decide) (fun _ x => x),m,a,b⟩

/-- Only the success path calls the packer. All four words outside its
budget are ordinary instructions. Both exits share the register restore. -/
theorem success {r : MRVal} {f : FtsOut} {o : Nat → LayerOut}
    (hp : s.pc = hsP 242) (hF : Fr F) (sp : s.getReg .x2 = BitVec.ofNat 64 F)
    (env : Env s seed t3 gd)
    (r0 : s.getMem ADDR_R97 = r.extractLsb' 0 64)
    (r1 : s.getMem (ADDR_R97 + 8#64) = (r.extractLsb' 64 SALT_HI).setWidth 64)
    (carry : W2At s ADDR_CARRY (authTopStrip (topSib t3 gd.pos.lf3.val)).1)
    (hf : SgTop.FtsFine gd.pos.uLog f) (ho : ∀ l < 4, SgTop.Fine t3 gd.pos l (o l))
    (fm : FtsInMem s gd f) (lm : ∀ l < 4, LayerInMem s gd.pos l (o l)) :
    ∃ t k j, k ≤ 65004 ∧ j ≤ 65004 ∧ PkStub.PkSteps s k j t ∧
      t.pc = hsP 243 ∧ t.getReg .x10 = 1#64 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(80,2856),(0x1800,0x1fd0),(0x3600,0x3810),stk s 80] s t ∧
      readBuffer t 80 S_BYTES = encodeSig (mkSig r gd.pos f o) := by
  have z := symRun_cold_sound doneAt img.pack s hp trivial
  have y := symRun_cold_sound callAt (CodeAt.sub img.tail 0 1 (by decide)) (doneAt.res.toState s) rfl trivial
  let u := callAt.res.toState (doneAt.res.toState s)
  have ru : RegsPreserved callerClob s u := by
    have r : RegsPreserved [] s (doneAt.res.toState s) := SymState.regsPreserved rfl _ _
    have a : RegsPreserved [.x1] (doneAt.res.toState s) u := SymState.regsPreserved rfl _ _
    exact r.trans a (by decide) (by decide)
  have e : Env u seed t3 gd := env.same (fun _ => rfl)
  have := hF.num
  have bound := hF.lo
  have us : (u.getReg .x2).toNat = F := by
    rw [ru _ (by decide),sp,bv_ofNat_toNat_of_lt (by omega)]
  have stack : StackMS u 80 := by
    unfold StackMS
    rw [us]
    exact ⟨hF.f8,by omega,by unfold MEMORY_BYTES; omega⟩
  have fu : FtsInMem u gd f := Offer.saved hF fm (fun _ _ => rfl)
  have lu : ∀ l < 4, LayerInMem u gd.pos l (o l) := fun l hl =>
    lim_frame hF hl (lm l hl) (fun _ _ => rfl)
  obtain ⟨v,k,j,hk,hj,x,⟨pv,rv,mv⟩,buf⟩ := Reopen.pack (s := u) rfl e.ro e.gd stack
    (by rw [us]; unfold VM_HI; omega) (by omega) r0 r1 carry hf ho fu lu
  have ra : u.getReg .x1 = 0x4fcc#64 := by unfold u; cev [callAt.res,doneAt.res]
  rw [ra,show 0x4fcc#64 &&& ~~~1#64 = 0x4fcc#64 from rfl] at pv
  have b := symRun_cold_sound backAt (CodeAt.sub img.tail 1 2 (by decide)) v pv trivial
  have rb : RegsPreserved [.x10] v (backAt.res.toState v) := SymState.regsPreserved rfl _ _
  have a := ru.trans rv (c := callerClob) (fun _ h => h) (fun _ h => h)
  exact ⟨_,1+1+k+2,1+1+j+2,by omega,by omega,(PkStub.PkSteps.ct (z.trans y) x).tc b,rfl,rfl,
    a.trans rb (fun _ h => h) (by decide),mv,buf⟩
end
end ShrincsGolfCandidate.S2769.Machine.Retry.Return
namespace ShrincsGolfCandidate.S2769.Machine.Retry.Lookup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open HtS FtsOwn
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

open ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Machine
variable {s t : MachineState} {seed : BitVec 128} {gd : GoodDigest} {t3 : Scheme.Top}
variable {F n l : Nat} {cache : PrefixCache} {up : Node}
variable {i H : Nat} {p : HTPos}
section
variable (img : ImageAt)
include img

theorem crown (hp : s.pc = pc 6) (x : s.getReg .x5 = 0x740000#64)
    (lr : LR s F 3 3 (topH 3) p) :
    ∃ t, ColdSteps s 6 6 t ∧ t.pc = pc 12 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(Reopen.row 3,Reopen.row 3+56)] s t ∧
      Reopen.Saved t p 3 (topH 3) (cell s (Reopen.row 3+40)).toNat := by
  refine ⟨_,symRun_cold_sound crownAt (CodeAt.sub img 6 6 (by decide)) _ hp (by cev [crownAt.res,x]; decide),
    rfl,SymState.regsPreserved rfl _ _,HtS.memOne (by decide) fun a ha => ?_,?_⟩
  · cev [crownAt.res,x]
    simp only [if_neg (ha 0x7403f0 (by decide) (by decide)),if_neg (ha 0x7403e0 (by decide) (by decide)),
      if_neg (ha 0x7403d8 (by decide) (by decide)),if_neg (ha 0x7403d0 (by decide) (by decide)),
      if_neg (ha 0x7403c8 (by decide) (by decide)),if_neg (ha 0x7403c0 (by decide) (by decide))]
  · constructor <;> cev [crownAt.res,x,lr.x20,lr.x21,lr.x22,lr.x23,lr.x25,lr.x27,
      Reopen.row,cell,BitVec.ofNat_toNat] <;> rfl
end

structure Fields (s : MachineState) (p : HTPos) (l : Nat) : Prop where
  tree : s.getReg .x13 = W (htTree l p.nat)
  rowPtr : s.getReg .x16 = W (RODATA_LO + 128*l)
  layer : s.getReg .x17 = W l
  leaf : s.getReg .x28 = W (p.leafAt l)

structure Child (s : MachineState) (p : HTPos) (l : Nat) : Prop extends Fields s p l where
  idx : s.getReg .x29 = W (lfN l (p.leafAt l))

abbrev kept := [Reg.x13,.x16,.x17,.x28,.x29]
theorem Child.keep {rs : List Reg} (h : Child s p l) (r : RegsPreserved rs s t)
    (dis : ∀ a ∈ kept, a ∉ rs) : Child t p l :=
  ⟨⟨(r _ (dis _ (by decide))).trans h.tree,(r _ (dis _ (by decide))).trans h.rowPtr,
    (r _ (dis _ (by decide))).trans h.layer,(r _ (dis _ (by decide))).trans h.leaf⟩,
    (r _ (dis _ (by decide))).trans h.idx⟩

section
variable (img : ImageAt)
include img

theorem child (hl : l < 3) (hp : s.pc = pc 12) (lr : LR s F (l+1) (l+1) H gd.pos)
    (env : Env s seed t3 gd) :
    ∃ t, ColdSteps s 12 12 t ∧ t.pc = SG_PC_leaf_pos ∧ t.getReg .x1 = pc 24 ∧
      t.getReg .x10 = W (gd.pos.leafAt l) ∧ t.getReg .x11 = W (htDeep l) ∧
      Fields t gd.pos l ∧ RegsPreserved callerClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have off := (env.mt (l := l+1) (by omega)).off
  have deep := (env.mt (l := l) (by omega)).deep
  have lf := env.gd.leaf l (by omega)
  have pos := env.gd.pos
  have hR : RODATA_LO = 16775792 := rfl
  have e : W (l+1) + 18446744073709551615#64 = W l := by interval_cases l <;> decide
  have u : W (16775792+128*(l+1)) + 18446744073709551488#64 = W (16775792+128*l) := by
    interval_cases l <;> decide
  have a : (W l <<< 3) + 4328#64 = W (4320+(8+8*l)) := by interval_cases l <;> decide
  have de : W (16775792+128*(l+1)+18446744073709551592) = W (16775792+128*l+104) := by interval_cases l <;> decide
  have uu : W (16775792+128*(l+1)+18446744073709551488) = W (16775792+128*l) := by interval_cases l <;> decide
  have b : htBitOffset (l+1) = htBitOffset l + htHeight l := by interval_cases l <;> decide
  have small : htBitOffset (l+1) < 64 := by interval_cases l <;> decide
  have lr27 := lr.x27
  simp only [hR,ADDR_POS,bv_ofNat_add] at off deep lf pos lr27
  refine ⟨_,symRun_cold_sound childAt (CodeAt.sub img 12 12 (by decide)) _ hp ?_,rfl,rfl,?_,?_,
    ⟨?_,?_,?_,?_⟩,SymState.regsPreserved rfl _ _,fun _ => rfl⟩
  all_goals cev [childAt.res,lr.x20,lr27,hR,W,e,u,de,uu,HtS.sh3,a,lf,deep,off,pos]
  · interval_cases l <;> decide
  · rw [bv_ofNat_toNat_of_lt (by omega),Nat.mod_eq_of_lt small,shr_nat _ (lt_trans (posNat_lt gd.pos) (by decide)),b,htTree]

theorem index (hl : l < 3) (hp : s.pc = pc 24) (h : Fields s gd.pos l)
    (env : Env s seed t3 gd) (x : s.getReg .x10 = W (leafIdx l (gd.pos.leafAt l)))
    (y : s.getReg .x11 = W (shallow l (gd.pos.leafAt l))) :
    ∃ t, ColdSteps s 5 5 t ∧ t.pc = pc 29 ∧ Child t gd.pos l ∧
      RegsPreserved callerClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have height := (env.mt (l := l) (by omega)).h
  have m := h.rowPtr
  unfold W at m
  rw [← m] at height
  have hh : 9 ≤ htHeight l ∧ htHeight l ≤ 10 := by interval_cases l <;> decide
  have sh := (pos_nums gd.pos (l := l) (by omega)).2.1
  refine ⟨_,symRun_cold_sound indexAt (CodeAt.sub img 24 5 (by decide)) _ hp ?_,rfl,⟨?_,?_⟩,
    SymState.regsPreserved rfl _ _,fun _ => rfl⟩
  · cev [indexAt.res,m]; interval_cases l <;> decide
  · exact ⟨h.tree,h.rowPtr,h.layer,h.leaf⟩
  · cev [indexAt.res,height,x,y,W]
    rw [bv_ofNat_sub (by omega) (by omega),bv_ofNat_toNat_of_lt (by omega),Nat.mod_eq_of_lt (by omega),
      shlN (a := 1) (by omega) (by rw [Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)),
      bv_ofNat_add,Nat.one_mul]

theorem fields (hl : l < 3) (hp : s.pc = pc 12) (lr : LR s F (l+1) (l+1) H gd.pos)
    (env : Env s seed t3 gd) :
    ∃ t, ColdSteps s 24 24 t ∧ t.pc = pc 29 ∧ Child t gd.pos l ∧
      RegsPreserved callerClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u,z,pu,ra,x,y,h,r,m⟩ := child img hl hp lr env
  obtain ⟨v,q,a,b,pv,r',m'⟩ := TreeCold.cold_leaf_pos u pu l _ (by omega)
    (pos_nums gd.pos (l := l) (by omega)).1 x y
  rw [ra,show pc 24 &&& ~~~1#64 = pc 24 from rfl] at pv
  have eq : ∀ a, v.getMem a = s.getMem a := fun a => (m' a (by simp)).trans (m a)
  have h' : Fields v gd.pos l := ⟨(r' _ (by decide)).trans h.tree,(r' _ (by decide)).trans h.rowPtr,
    (r' _ (by decide)).trans h.layer,(r' _ (by decide)).trans h.leaf⟩
  obtain ⟨t,w,pt,d,rt,mt⟩ := index img hl pv h' (env.same eq) a b
  exact ⟨t,(z.trans q).trans w,pt,d,(r.trans r' (c := callerClob) (fun _ x => x) (by decide)).trans rt
    (fun _ x => x) (fun _ x => x),fun a => (mt a).trans (eq a)⟩
end

/-- The scan chooses the newest saved record, or the next free slot. -/
def Slot (s : MachineState) (p : HTPos) (l i : Nat) (c : PrefixCache) : Prop :=
  match c.wins.lookup (l,htTree l p.nat) with
  | none => i = (wins l c.wins).length
  | some w => i < (wins l c.wins).length ∧ WinAt s l i (htTree l p.nat) w

abbrev flag (s : MachineState) (p : HTPos) (l : Nat) (c : PrefixCache) :=
  s.getReg .x10 = 0#64 ↔ c.wins.lookup (l,htTree l p.nat) = none

section
variable (img : ImageAt)
include img

theorem call (hl : l < 3) (hp : s.pc = pc 29) (h : Child s p l) :
    ∃ t, ColdSteps s 10 10 t ∧ t.getReg .x1 = pc 39 ∧
      Probe.Input t (recordAt l 0) 0x21000 (cell t (Commit.counter l)).toNat (W (htTree l p.nat)) ∧
      t.getReg .x31 = cell s (Commit.counter l) ∧ Child t p l ∧
      RegsPreserved callerClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have a : W l <<< 3 + 0x740000#64 = W (Commit.counter l) := by interval_cases l <;> decide
  have b : 0x820000#64 + (W l <<< 8) = W (recordAt l 0) := by interval_cases l <;> decide
  have r : RegsPreserved [.x1,.x5,.x6,.x10,.x11,.x12,.x31] s (probeAt.res.toState s) :=
    SymState.regsPreserved rfl _ _
  refine ⟨_,symRun_cold_sound probeAt (CodeAt.sub img 29 10 (by decide)) _ hp ?_,rfl,
    ⟨rfl,?_,?_,rfl,h.tree⟩,?_,h.keep r (by decide),r.mono (by decide),fun _ => rfl⟩
  all_goals cev [probeAt.res,h.layer,HtS.sh3,TR.rsh8,W,a,b,cell,Probe.W,BitVec.ofNat_toNat]
  all_goals interval_cases l <;> first | decide | rfl

theorem choose {v : Nat} (hp : s.pc = pc 39) (x11 : s.getReg .x11 = W (recordAt l 0))
    (x12 : s.getReg .x12 = W 0x21000) (x31 : s.getReg .x31 = W v)
    (pick : if s.getReg .x10 = 0#64 then i = v else s.getReg .x14 = W (recordAt l i)) :
    ∃ t k j, k ≤ 3 ∧ j ≤ 6 ∧ ColdSteps s k j t ∧ t.pc = pc 42 ∧
      t.getReg .x14 = W (recordAt l i) ∧ RegsPreserved [.x14] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have z := symRun_cold_sound testAt (CodeAt.sub img 39 1 (by decide)) s hp trivial
  have r : RegsPreserved [] s (testAt.res.toState s) := SymState.regsPreserved rfl _ _
  split at pick
  next e =>
    subst i
    have q : (testAt.res.toState s).pc = pc 40 := by cev [testAt.res,e]; rfl
    have y := symRun_cold_sound freshAt (CodeAt.sub img 40 2 (by decide)) _ q trivial
    have rt : RegsPreserved [.x14] (testAt.res.toState s) (freshAt.res.toState (testAt.res.toState s)) :=
      SymState.regsPreserved rfl _ _
    refine ⟨_,3,6,le_rfl,le_rfl,z.trans y,rfl,?_,r.trans rt (by decide) (fun _ x => x),fun _ => rfl⟩
    cev [freshAt.res,testAt.res,x31,x11,x12,W,bv_ofNat_mul]
    unfold recordAt base
    congr 1
    omega
  next e =>
    exact ⟨_,1,1,by decide,by decide,z,by cev [testAt.res,bne_iff_ne]; rw [if_pos e],pick,r.mono (by decide),fun _ => rfl⟩

theorem lookup (hl : l < 3) (hp : s.pc = pc 29) (h : Child s p l)
    (st : Commit.Stage s n (l+1) cache) :
    ∃ t k j i, k ≤ 166 ∧ j ≤ 244 ∧ i ≤ n ∧ ColdSteps s k j t ∧ t.pc = pc 42 ∧
      Slot s p l i cache ∧ flag t p l cache ∧ t.getReg .x14 = W (recordAt l i) ∧
      Child t p l ∧ RegsPreserved callerClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u,z,ra,inp,cnt,hu,r,m⟩ := call img hl hp h
  have same : MemEqOutside [] s u := fun a _ => m a
  have st' := st.frame same (by simp)
  have size := st.rest l (by omega)
  obtain ⟨v,k,j,hk,hj,y,pv,rv,mv,out⟩ := Probe.lookup_run st'.saved hl (size.trans st.bound)
    (TR.tree_lt p l) inp
  rw [ra,show pc 39 &&& ~~~1#64 = pc 39 from rfl] at pv
  obtain ⟨i,hi,slot,fl,pick⟩ : ∃ i, i ≤ n ∧ Slot s p l i cache ∧ flag v p l cache ∧
      if v.getReg .x10 = 0#64 then i = (wins l cache.wins).length else v.getReg .x14 = W (recordAt l i) := by
    unfold Slot flag
    cases e : cache.wins.lookup (l,htTree l p.nat) with
    | none =>
      rw [e] at out
      exact ⟨_,size,rfl,iff_of_true out.1 rfl,by rw [if_pos out.1]⟩
    | some w =>
      rw [e] at out
      obtain ⟨i,hi,win,num,ptr⟩ := out
      have bound := st.bound
      unfold REJ_CAP at bound
      have ne : v.getReg .x10 ≠ 0#64 := by rw [num]; exact ofNat_ne (by omega) (by decide) (by omega)
      exact ⟨i,by omega,⟨hi,Commit.keepWin hl (by unfold REJ_CAP; omega)
        (rs := []) (fun a _ => (m a).symm) (by simp) win⟩,by simp [ne],by rw [if_neg ne]; exact ptr⟩
  have num : v.getReg .x31 = W (wins l cache.wins).length :=
    (rv _ (by decide)).trans (cnt.trans (st.saved.win l hl).2.1)
  obtain ⟨t,a,b,ha,hb,x,pt,ptr,rt,mt⟩ := choose img pv ((rv _ (by decide)).trans inp.base)
    ((rv _ (by decide)).trans inp.stride) num pick
  exact ⟨t,10+k+a,10+j+b,i,by omega,by omega,hi,(z.trans y).trans x,pt,slot,
    by unfold flag; rw [rt _ (by decide)]; exact fl,ptr,(hu.keep rv (by decide)).keep rt (by decide),
    (r.trans rv (c := callerClob) (fun _ x => x) (by decide)).trans rt (fun _ x => x) (by decide),
    fun d => (mt d).trans ((mv d).trans (m d))⟩
end

structure Ptr (s : MachineState) (p : HTPos) (l i : Nat) : Prop extends Child s p l where
  row : s.getReg .x5 = W (Reopen.row l)
  heapPtr : s.getReg .x6 = W (heap l i)
  digits : s.getReg .x7 = W (recordAt l i + 8)
  first : s.getReg .x15 = W 0x1260

abbrev writes (l : Nat) := [(Reopen.row l,Reopen.row l+56),(Reopen.row (l+1)+40,Reopen.row (l+1)+48)]
abbrev scratch (F : Nat) := [(F+192,F+224)]
abbrev saveCl := [Reg.x5,.x6,.x7,.x15]
section
variable (img : ImageAt)
include img

theorem locate (hl : l < 3) (hp : s.pc = pc 42) (h : Child s p l)
    (ptr : s.getReg .x14 = W (recordAt l i)) :
    ∃ t, ColdSteps s 14 14 t ∧ t.pc = pc 56 ∧ Ptr t p l i ∧
      RegsPreserved saveCl s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have r : RegsPreserved saveCl s (locAt.res.toState s) := SymState.regsPreserved rfl _ _
  refine ⟨_,symRun_cold_sound locAt (CodeAt.sub img 42 14 (by decide)) _ hp trivial,rfl,
    ⟨h.keep r (by decide),?_,?_,?_,rfl⟩,r,fun _ => rfl⟩
  · interval_cases l <;> cev [locAt.res,h.layer] <;> decide
  · have eq : W (heap l i) = W (heap l 0) - W (recordAt l 0) + W (recordAt l i) := by
      unfold heap recordAt base W
      simp only [BitVec.ofNat_add]
      abel
    rw [eq]
    interval_cases l <;> cev [locAt.res,h.layer,ptr] <;> rfl
  · cev [locAt.res,ptr,W]

theorem save (hl : l < 3) (hp : s.pc = pc 56) (h : Ptr s p l i) :
    ∃ t, ColdSteps s 8 8 t ∧ t.pc = pc 64 ∧ (∀ r, t.getReg r = s.getReg r) ∧
      MemEqOutside (writes l) s t ∧ Reopen.Saved t p l (heap l i) 0x1260 ∧
      cell t (Reopen.row (l+1)+40) = W (recordAt l i + 8) := by
  have r : RegsPreserved [] s (saveAt.res.toState s) := SymState.regsPreserved rfl _ _
  refine ⟨_,symRun_cold_sound saveAt (CodeAt.sub img 56 8 (by decide)) _ hp ?_,rfl,
    fun a => r a (by simp),fun a ha => ?_,?_,?_⟩
  · interval_cases l <;> cev [saveAt.res,h.row] <;> decide
  · have ne (j : Nat) (hj : j < 56 ∨ j = 104) : a ≠ W (Reopen.row l+j) := by
      rintro rfl
      unfold writes Reopen.row at ha
      crngat ha
      simp only [W,BitVec.toNat_ofNat] at ha
      omega
    cev [saveAt.res,h.row,W]
    simp only [if_neg (ne 104 (by decide)),if_neg (ne 48 (by decide)),if_neg (ne 40 (by decide)),
      if_neg (ne 32 (by decide)),if_neg (ne 24 (by decide)),if_neg (ne 16 (by decide)),
      if_neg (ne 8 (by decide)),if_neg (show a ≠ BitVec.ofNat 64 (Reopen.row l) from ne 0 (by decide))]
  · constructor <;> interval_cases l <;> cev [saveAt.res,h.row,h.tree,h.leaf,h.idx,h.heapPtr,h.rowPtr,
      h.first,h.layer,W,Reopen.row] <;> rfl
  · interval_cases l <;> cev [saveAt.res,h.row,h.digits,cell,W,Reopen.row] <;> rfl

theorem miss (hp : s.pc = pc 65) (fr : Fr F) (sp : s.getReg .x2 = W F) (h : Child s p l) :
    ∃ t, ColdSteps s 4 4 t ∧ t.pc = hsP 88 ∧ TR.Target t F l p ∧
      RegsPreserved [] s t ∧ MemEqOutside (scratch F) s t := by
  have b := fr.num
  have f := fr.f8
  refine ⟨_,symRun_cold_sound missAt (CodeAt.sub img 65 4 (by decide)) _ hp ?_,rfl,⟨?_,?_,?_⟩,
    SymState.regsPreserved rfl _ _,HtS.memOne (by omega) fun a ha => ?_⟩
  all_goals cev [missAt.res,sp,h.tree,h.leaf,h.rowPtr,W]
  · exact ⟨accS0 (by omega) (by omega),accS0 (by omega) (by omega),accS0 (by omega) (by omega)⟩
  · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega)),if_neg (ofNat_ne (by omega) (by omega) (by omega))]; rfl
  · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]; rfl
  · rfl
  · rw [if_neg (ha _ (by omega) (by omega)),if_neg (ha _ (by omega) (by omega)),if_neg (ha _ (by omega) (by omega))]

theorem hit (hp : s.pc = pc 69) (sp : s.getReg .x2 = W F) (h : Ptr s p l i) :
    ∃ t, ColdSteps s 7 7 t ∧ t.pc = Hit.pc ∧ LR t F l l (heap l i) p ∧
      RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_,symRun_cold_sound hitAt (CodeAt.sub img 69 7 (by decide)) _ hp trivial,rfl,?_,
    SymState.regsPreserved rfl _ _,fun _ => rfl⟩
  constructor <;> cev [hitAt.res,sp,h.tree,h.leaf,h.idx,h.heapPtr,h.rowPtr,h.layer]

end

theorem Ptr.same {i : Nat} (h : Ptr s p l i) (eq : ∀ a, t.getReg a = s.getReg a) : Ptr t p l i :=
  ⟨h.toChild.keep (rs := []) (fun a _ => eq a) (by simp),(eq _).trans h.row,
    (eq _).trans h.heapPtr,(eq _).trans h.digits,(eq _).trans h.first⟩

theorem savedChange {a b : Nat} (h : Reopen.Saved s p l H a)
    (same : ∀ j < 56, j % 8 = 0 → j ≠ 40 → cell t (Reopen.row l+j) = cell s (Reopen.row l+j))
    (arg : cell t (Reopen.row l+40) = W b) :
    Reopen.Saved t p l H b :=
  ⟨(same 0 (by decide) (by decide) (by decide)).trans h.tree,(same 8 (by decide) (by decide) (by decide)).trans h.leaf,
    (same 16 (by decide) (by decide) (by decide)).trans h.idx,(same 24 (by decide) (by decide) (by decide)).trans h.heap,
    (same 32 (by decide) (by decide) (by decide)).trans h.rowPtr,arg,(same 48 (by decide) (by decide) (by decide)).trans h.layer⟩

theorem savedKeep {a : Nat} (h : Reopen.Saved s p l H a)
    (same : ∀ j < 56, cell t (Reopen.row l+j) = cell s (Reopen.row l+j)) :
    Reopen.Saved t p l H a :=
  savedChange h (fun j hj _ _ => same j hj) ((same 40 (by decide)).trans h.args)

section
variable (img : ImageAt)
include img

theorem jump (hp : s.pc = pc 64) (fr : Fr F) (parent : LR s F (l+1) (l+1) H p)
    (cr : s.getReg .x8 = W (auth0Strip (l+1) up).2) (fl : flag s p l cache) (ptr : Ptr s p l i) :
    ∃ t k, k ≤ 8 ∧ ColdSteps s k k t ∧ (∃ h, Hit.Ready t p F l h up cache) ∧
      RegsPreserved allClob s t ∧ MemEqOutside (scratch F) s t := by
  have z := symRun_cold_sound branchAt (CodeAt.sub img 64 1 (by decide)) s hp trivial
  have r : RegsPreserved [] s (branchAt.res.toState s) := SymState.regsPreserved rfl _ _
  have pt := ptr.same (t := branchAt.res.toState s) (fun a => r a (by simp))
  unfold Hit.Ready
  cases e : cache.wins.lookup (l,htTree l p.nat) with
  | none =>
    have pc' : (branchAt.res.toState s).pc = pc 65 := by cev [branchAt.res,fl.mpr e]; rfl
    obtain ⟨t,y,hp',target,rt,mt⟩ := miss img pc' fr ((r _ (by decide)).trans parent.x2) pt.toChild
    have rr := r.trans rt (c := []) (by decide) (by decide)
    exact ⟨t,5,by decide,z.trans y,⟨H,hp',parent.keep (rr.mono (by decide)),target,
      (rr _ (by decide)).trans cr⟩,rr.mono (by decide),mt⟩
  | some w =>
    have ne : s.getReg .x10 ≠ 0#64 := fun v => by have := fl.mp v; rw [e] at this; contradiction
    have pc' : (branchAt.res.toState s).pc = pc 69 := by cev [branchAt.res,bne_iff_ne]; rw [if_pos ne]
    obtain ⟨t,y,hp',lr,rt,mt⟩ := hit img pc' ((r _ (by decide)).trans parent.x2) pt
    exact ⟨t,8,le_rfl,z.trans y,⟨_,hp',lr⟩,r.trans rt (by decide) (fun _ x => x),fun a _ => mt a⟩

theorem prepare {B a : Nat} (hl : l < 3) (fr : Fr F) (hp : s.pc = pc 42)
    (h : Child s p l) (ptr : s.getReg .x14 = W (recordAt l i)) (fl : flag s p l cache)
    (parent : LR s F (l+1) (l+1) H p) (cr : s.getReg .x8 = W (auth0Strip (l+1) up).2)
    (prev : Reopen.Saved s p (l+1) B a) :
    ∃ t k, k ≤ 30 ∧ ColdSteps s k k t ∧ (∃ h, Hit.Ready t p F l h up cache) ∧
      RegsPreserved allClob s t ∧ MemEqOutside (writes l ++ scratch F) s t ∧
      Reopen.Saved t p l (heap l i) 0x1260 ∧ Reopen.Saved t p (l+1) B (recordAt l i+8) := by
  obtain ⟨u,z,pu,d,r,m⟩ := locate img hl hp h ptr
  obtain ⟨v,y,pv,rv,mv,sv,arg⟩ := save img hl pu d
  have rr : RegsPreserved saveCl s v := fun a ha => (rv a).trans (r a ha)
  have f : flag v p l cache := by unfold flag; rw [rr _ (by decide)]; exact fl
  obtain ⟨t,k,hk,x,ready,rt,mt⟩ := jump img pv fr (parent.keep (rr.mono (by decide)))
    ((rr _ (by decide)).trans cr) f (d.same rv)
  have b := fr.num
  have hold : ∀ q < 4, ∀ j < 56, cell t (Reopen.row q+j) = cell v (Reopen.row q+j) := by
    intro q hq j hj
    exact mem_nat mt (by unfold Reopen.row; omega) (by unfold Reopen.row scratch; crng; omega)
  refine ⟨t,14+8+k,by omega,(z.trans y).trans x,ready,rr.trans rt (by decide) (fun _ x => x),
    fun a ha => (mt a (fun b hb => ha b (List.mem_append_right _ hb))).trans
      ((mv a (fun b hb => ha b (List.mem_append_left _ hb))).trans (m a)),
    savedKeep sv (hold _ (by omega)),savedChange prev ?_ ((hold _ (by omega) 40 (by decide)).trans arg)⟩
  intro j hj hj8 ne
  · exact (hold _ (by omega) j hj).trans ((mem_nat mv (by unfold Reopen.row; omega)
      (by unfold writes Reopen.row; crng; omega)).trans (m _))
end

abbrev setupR (l F : Nat) :=
  [(Reopen.row l,Reopen.row (l+2)),(0x740400,0x740408),(F+192,F+224)]

theorem setup_safe (hl : l < 3) (fr : Fr F) (lo : 0xfcfb00+304 ≤ F) :
    ∀ a ∈ setupR l F, Free a ∧ Commit.Disjoint a := by
  have b := fr.num
  unfold setupR Reopen.row
  crng
  unfold Free Commit.Disjoint RO_MS
  simp only
  unfold RO_MS at b
  omega

theorem Slot.keep {rs : List (Nat × Nat)} (hl : l < 3) (hi : i ≤ REJ_CAP)
    (h : Slot s p l i cache) (m : MemEqOutside rs s t)
    (safe : ∀ a ∈ rs, Commit.Disjoint a) : Slot t p l i cache := by
  unfold Slot at *
  split at h
  · exact h
  · exact ⟨h.1,Commit.keepWin hl hi m (fun a ha => (safe a ha).2.2) h.2⟩

/-- Only the top descriptor is initialized from the current heap register.
Each other parent already has its selected heap from the preceding probe. -/
def Parent (s : MachineState) (p : HTPos) (l B : Nat) :=
  if l = 2 then B = topH 3 else Reopen.Saved s p (l+1) B 0x1260

section
variable (img : ImageAt)
include img
variable {B : Nat}

theorem init (hl : l < 3) (hp : s.pc = pc 0)
    (lr : LR s F (l+1) (l+1) (topH (l+1)) p) (h : Parent s p l B) :
    ∃ t k, k ≤ 11 ∧ ColdSteps s k k t ∧ t.pc = pc 12 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(Reopen.row (l+1),Reopen.row (l+2)),(0x740400,0x740408)] s t ∧
      Descend.Tagged t (l+1) ∧ ∃ a, Reopen.Saved t p (l+1) B a := by
  obtain ⟨u,z,pu,r,m⟩ := dispatch img hp (by omega) lr.x20
  simp only [Nat.succ_ne_zero,if_false] at pu z
  obtain ⟨v,y,pv,x5,tg,rv,mv⟩ := tag img pu hl ((r _).trans lr.x20)
  have rr : RegsPreserved callerClob s v := fun a ha => (rv a ha).trans (r a)
  have mm : MemEqOutside [(0x740400,0x740408)] s v := fun a ha => (mv a ha).trans (m a)
  unfold Parent at h
  split at h
  next e =>
    subst l B
    rw [if_pos rfl] at pv
    obtain ⟨t,x,pt,rt,mt,sv⟩ := crown img pv x5 (lr.keep (rr.mono (by decide)))
    refine ⟨t,11,le_rfl,(z.trans y).trans x,pt,rr.trans rt (fun _ x => x) (fun _ x => x),
      fun a ha => ?_,?_,_,sv⟩
    · unfold Reopen.row at *
      crngat ha
      exact (mt a (by crng; omega)).trans (mm a (by crng; omega))
    · exact (mem_nat mt (by decide) (by crng; decide)).trans tg
  next e =>
    rw [if_neg e] at pv
    refine ⟨v,5,by decide,z.trans y,pv,rr,fun a ha => mm a (fun b hb => ha b (List.mem_cons_of_mem _ hb)),
      tg,_,savedKeep h ?_⟩
    intro j hj
    exact mem_nat mm (by unfold Reopen.row; omega) (by unfold Reopen.row; crng; omega)

/-- From carry dispatch to a hit or fresh search. The slot number is
retained even on a hit so that repeated keys use the very record found. -/
theorem run (hl : l < 3) (fr : Fr F) (lo : 0xfcfb00+304 ≤ F) (hp : s.pc = pc 0)
    (env : Env s seed t3 gd) (stage : Commit.Stage s n (l+1) cache)
    (lr : LR s F (l+1) (l+1) (topH (l+1)) gd.pos)
    (cr : s.getReg .x8 = W (auth0Strip (l+1) up).2) (prev : Parent s gd.pos l B) :
    ∃ t k j i, k ≤ 231 ∧ j ≤ 309 ∧ i ≤ n ∧ ColdSteps s k j t ∧
      RegsPreserved allClob s t ∧ MemEqOutside (setupR l F) s t ∧
      Env t seed t3 gd ∧ Commit.Stage t n (l+1) cache ∧ Descend.Tagged t (l+1) ∧
      (∃ h, Hit.Ready t gd.pos F l h up cache) ∧ Slot t gd.pos l i cache ∧
      Reopen.Saved t gd.pos l (heap l i) 0x1260 ∧ Reopen.Saved t gd.pos (l+1) B (recordAt l i+8) := by
  obtain ⟨u,k,hk,z,pu,r,m,tg,a,sv⟩ := init img hl hp lr prev
  have em := env.frame m (by unfold Reopen.row; crng; unfold Free RO_MS; simp only; omega)
  obtain ⟨v,y,pv,h,rv,mv⟩ := fields img hl pu (lr.keep (r.mono (by decide))) em
  have mv' : MemEqOutside [] u v := fun a _ => mv a
  have st := (stage.frame m (by unfold Reopen.row; crng; unfold Commit.Disjoint; simp only; omega)).frame mv' (by simp)
  obtain ⟨w,d,e,i,hd,he,hi,x,pw,slot,fl,ptr,hw,rw',mw⟩ := lookup img hl pv h st
  have rw0 := (r.trans rv (c := callerClob) (fun _ x => x) (fun _ x => x)).trans rw'
    (c := callerClob) (fun _ x => x) (fun _ x => x)
  have same : ∀ a, w.getMem a = u.getMem a := fun a => (mw a).trans (mv a)
  obtain ⟨t,b,hb,q,ready,rt,mt,sv',prev'⟩ := prepare img hl fr pw hw ptr fl (lr.keep (rw0.mono (by decide)))
    ((rw0 _ (by decide)).trans cr) (savedKeep sv (fun _ _ => same _))
  have mem : MemEqOutside (setupR l F) s t := by
    intro a ha
    unfold setupR Reopen.row at ha
    crngat ha
    simp only [writes, Reopen.row, scratch,List.cons_append,List.nil_append] at mt
    exact (mt a (by crng; omega)).trans ((same a).trans (m a (by unfold Reopen.row; crng; omega)))
  have sf := setup_safe hl fr lo
  have bnd := fr.num
  refine ⟨t,k+24+d+b,k+24+e+b,i,by omega,by omega,hi,((z.trans y).trans x).trans q,
    rw0.trans rt (by decide) (fun _ x => x),mem,env.frame mem (fun a h => (sf a h).1),
    stage.frame mem (fun a h => (sf a h).2),?_,ready,?_,sv',prev'⟩
  · exact (mem_nat mt (by decide) (by simp only [writes, Reopen.row, scratch,List.cons_append,List.nil_append]; crng; omega)).trans ((same _).trans tg)
  · have m' : MemEqOutside (writes l ++ scratch F) v t := fun a ha => (mt a ha).trans (mw a)
    exact slot.keep hl (hi.trans stage.bound) m' (by simp only [writes, Reopen.row, scratch,List.cons_append,List.nil_append]; crng; unfold Commit.Disjoint; simp only; omega)
end

theorem combined {u : MachineState} {r q : List (Nat × Nat)}
    (m : MemEqOutside r s u) (m' : MemEqOutside q u t) : MemEqOutside (r ++ q) s t :=
  fun a ha => (m' a (fun b hb => ha b (List.mem_append_right _ hb))).trans
    (m a (fun b hb => ha b (List.mem_append_left _ hb)))

abbrev selectedR (l i F : Nat) := TR.freshR l F ++ Commit.ranges l i

theorem selectedSafe (hl : l < 3) (hi : i ≤ REJ_CAP) (fr : Fr F) (lo : 0xfcfb00+304 ≤ F) :
    ∀ a ∈ selectedR l i F, Free a ∧ (a.2 ≤ 0x740300 ∨ 0x740408 ≤ a.1) := by
  intro a ha
  rcases List.mem_append.mp ha with f|c
  · exact (Descend.fresh_safe hl fr lo a f).2
  · have ext := Commit.extent hl i
    have low : 0x800000 ≤ base i := by unfold base; omega
    have high := (record_room hi).2.2.2.2.2.2
    have len : htL (l+1) ≤ 22 := by interval_cases l <;> decide
    unfold Commit.ranges Commit.counter at c
    simp only [List.mem_cons,List.not_mem_nil,or_false] at c
    rcases c with rfl | rfl | rfl <;> unfold Free RO_MS <;> simp only <;> omega

/-- On a hit, publication does not write the cache. Use the exact slot
returned by the scan even if more than one record has this key. -/
theorem matchSlot {w : Selected} {j : Nat} (hl : l < 3) (hi : i ≤ REJ_CAP)
    (fr : Fr F) (lo : 0xfcfb00+304 ≤ F) (slot : Slot s p l i cache)
    (old : ∀ v, cache.wins.lookup (l,htTree l p.nat) = some v → w = v)
    (win : WinAt t l j (htTree l p.nat) w) (mem : MemEqOutside (selectedR l j F) s t)
    (miss : cache.wins.lookup (l,htTree l p.nat) = none → j = (wins l cache.wins).length)
    (hit : cache.wins.lookup (l,htTree l p.nat) ≠ none → MemEqOutside (TR.freshR l F) s t) :
    WinAt t l i (htTree l p.nat) w ∧ MemEqOutside (selectedR l i F) s t := by
  unfold Slot at slot
  cases e : cache.wins.lookup (l,htTree l p.nat) with
  | none =>
    rw [e] at slot
    have eq : i = j := Eq.trans slot (miss e).symm
    rw [eq]
    exact ⟨win,mem⟩
  | some v =>
    rw [e] at slot
    have same := hit (by rw [e]; simp)
    rw [old v e]
    exact ⟨Commit.keepWin hl hi same (fun a ha => (Descend.fresh_safe hl fr lo a ha).1.2.2) slot.2,
      fun a ha => same a (fun b hb => ha b (List.mem_append_left _ hb))⟩

theorem hold {rs : List (Nat × Nat)} {a : Nat} (hl : l < 4)
    (h : Reopen.Saved s p l H a) (m : MemEqOutside rs s t)
    (safe : ∀ x ∈ rs, x.2 ≤ 0x740300 ∨ 0x740408 ≤ x.1) : Reopen.Saved t p l H a := by
  refine savedKeep h ?_
  intro j hj
  exact mem_nat m (by unfold Reopen.row; omega) (fun x hx => by have := safe x hx; unfold Reopen.row; omega)

section
variable (img : ImageAt)
include img

/-- Execute one complete prefix lookup and selection, through the common
continuation of an active hit or a published new tree. -/
theorem selectLayer {B : Nat} (hl : l < 3) (fr : Fr F) (lo : 0xfcfb00+304 ≤ F) (hp : s.pc = pc 0)
    (env : Env s seed t3 gd) (stage : Commit.Stage s n (l+1) cache)
    (lr : LR s F (l+1) (l+1) (topH (l+1)) gd.pos)
    (cr : s.getReg .x8 = W (auth0Strip (l+1) up).2) (prev : Parent s gd.pos l B) :
    HybRun s (signTreeS (againU fullUP) seed gd.pos l up cache)
      (Hit.own l + 29*41438)
      (fun t o c => RegsPreserved allClob s t ∧ Cost c (Hit.own l + 30*41438) (Hit.blocks l) ∧
        match o with
        | none => MemEqOutside (setupR l F ++ (TR.freshR l F ++ Failure.changes)) s t ∧
            Descend.Stopped t gd.pos n (l+1) cache
        | some (w,xs,c') => t.pc = 0x4e34#64 ∧ Commit.Stage t n l c' ∧ ActiveAt t l xs ∧
           (∀ ds, SgTop.Fine t3 gd.pos l (openLayer gd.pos l w xs ds)) ∧
           Env t seed t3 gd ∧ Descend.Tagged t (l+1) ∧
           ∃ i, i ≤ n ∧ WinAt t l i (htTree l gd.pos.nat) w ∧
             MemEqOutside (setupR l F ++ selectedR l i F) s t ∧
             Reopen.Saved t gd.pos l (heap l i) 0x1260 ∧
             Reopen.Saved t gd.pos (l+1) B (recordAt l i+8)) := by
  obtain ⟨u,k,j,i,hk,hj,hi,z,r,m,e,st,tg,⟨H,ready⟩,slot,sv,parent⟩ :=
    run img hl fr lo hp env stage lr cr prev
  have y := Descend.layer fr lo hl e st tg ready
  have steps (a : Nat) : 29 * k + (a + 29*22 + 29*41104) ≤ a + 29*41438 := by clear * - hk; omega
  have charge (a : Nat) : 30 * k + (a + 30*41129) ≤ a + 30*41438 := by clear * - hk; omega
  refine Retry.H.hrun z (y.conseq le_rfl ?_) (steps _)
  rintro t o c ⟨rt,cost,out⟩ _ c0 h0
  refine ⟨r.trans rt (fun _ x => x) (fun _ x => x),cost_mono (Retry.H.cost_pre h0 cost) (charge _) le_rfl,?_⟩
  rcases o with _|⟨w,xs,c'⟩
  · exact ⟨combined m out.1,out.2⟩
  obtain ⟨pt,stage',act,fine,old,b,_,win,mem,miss,hit⟩ := out
  have bi := hi.trans stage.bound
  obtain ⟨win',mt⟩ := matchSlot hl bi fr lo slot old win mem miss hit
  have sf := selectedSafe hl bi fr lo
  have dis := fun a ha => (sf a ha).2
  exact ⟨pt,stage',act,fine,e.frame mt (fun a ha => (sf a ha).1),
    (mem_nat mt (by decide) fun a ha => by have := dis a ha; omega).trans tg,
    i,hi,win',combined m mt,hold (by omega) sv mt dis,hold (by omega) parent mt dis⟩
end

/-- The carry store is unchanged. The last jump goes to lookup at all
four levels, with the F case dispatched by the first two helper words. -/
abbrev RouteImage := CodeAt signImage (hsP 80) (hsC 80 7 ++ toLookup)
shrincs_block routeCarry := symRun {} (hsC 80 7 ++ toLookup) (hsP 80) 60

theorem storeCarry (img : RouteImage) {s : MachineState} {l : Nat} (hpc : s.pc = hsP 80) (hl : l < 4) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) :
    ∃ t, ColdSteps s 8 8 t ∧ t.pc = pc 0 ∧ t.getReg .x8 = s.getReg .x12 ∧ t.getMem (BitVec.ofNat 64 (0x10a0 + 16 * l)) = s.getReg .x10 ∧
      t.getMem (BitVec.ofNat 64 (0x10a0 + 16 * l + 8)) = s.getReg .x11 ∧ RegsPreserved [.x5, .x6, .x8] s t ∧ MemEqOutside [(0x10a0 + 16 * l, 0x10a0 + 16 * l + 16)] s t := by
  have e4 := shlN (a := l) (k := 4) (by decide) (by omega)
  have a0 : l * 2 ^ 4 + 4256 = 0x10a0 + 16 * l := by omega
  have a1 : l * 2 ^ 4 + 4264 = 0x10a0 + 16 * l + 8 := by omega
  refine ⟨_, symRun_cold_sound routeCarry img s hpc ?_, rfl, rfl, ?_, ?_,
    SymState.regsPreserved rfl s _, HtS.memOne (by omega) fun a ha => ?_⟩
  all_goals cev [routeCarry.res, h20, sh4, e4, a0, a1, beq_iff_eq]
  · exact ⟨accS0 (by omega) (by omega), accS0 (by omega) (by omega)⟩
  · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]; exact if_pos trivial
  · exact if_pos trivial
  · rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]

theorem divide (img : RouteImage) {t : MachineState} {up : Node} (hF : Fr F) (hl : l < 4) (h : LR t F l l (topH l) gd.pos) (henv : Env t seed t3 gd) (hpc : t.pc = hsP 75) (hn : NodeRegs t .x10 .x11 .x12 up)
    (hr : InMerkle up) :
    ∃ u k c, k ≤ 700 ∧ c ≤ 700 ∧ ColdSteps t k c u ∧ u.pc = pc 0 ∧ Sib u gd.pos F l up ∧ u.getReg .x8 = BitVec.ofNat 64 (auth0Strip l up).2 ∧
      RegsPreserved pClob t u ∧ MemEqOutside [(0x10a0 + 16 * l, 0x10a0 + 16 * l + 16), (F + 168, F + 192)] t u := by
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  obtain ⟨cT0, cT1⟩ := cT_bd hl
  obtain ⟨t1, s1, p1, n1, r1, m1⟩ := b6_run hpc hF.f8 (by omega) (by omega) h.x2 hn
  have mv : MetaV t1 (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l := (henv.frame m1 (by
    crng; unfold Free; simp only; omega)).mt hl
  obtain ⟨t2, s2, p2, v1, v12, r2, m2⟩ := b6a_run p1 hl ((r1 _ (by decide)).trans h.x27) mv
  obtain ⟨t3, k, c, hk, hc, s3, p3, v10, v11, w12, r3, m3⟩ := Sr.UO.divmod128_64_cold t2 p2 (nodeLo0 up) (nodeLo1 up) (htCarryT l) cT0 cT1
    (by rw [r2 _ (by decide), r1 _ (by decide), hn.1]) (by rw [r2 _ (by decide), r1 _ (by decide), hn.2.1]) v12
  rw [v1, ret_hsP (by decide)] at p3
  rw [node_val hr] at v10 v11 w12
  have R3 : RegsPreserved pClob t t3 := (r1.trans r2 (c := pClob) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)
  obtain ⟨t4, s4, p4, v8, c0, c1, r4, m4⟩ := storeCarry img p3 hl (h.keep R3).x20
  have R : RegsPreserved pClob t t4 := R3.trans r4 (fun _ h => h) (by decide)
  have M : MemEqOutside [(0x10a0 + 16 * l, 0x10a0 + 16 * l + 16), (F + 168, F + 192)] t t4 := fun a ha => by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m4 a (by crng; omega), m3, m2, m1 a (by crng; omega)]
  have e16 : ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1)) = BitVec.ofNat 64 (0x10a0 + 16 * l) := by
    rw [show ADDR_CARRY = BitVec.ofNat 64 0x1090 from rfl, bv_ofNat_add]; congr 1; omega
  refine ⟨t4, _, _, ?_, ?_, ((s1.trans s2).trans s3).trans s4, p4, ⟨h.keep R, hr, ?_, ⟨?_, ?_⟩⟩, ?_, R, M⟩
  · omega
  · omega
  · exact node_frame m4 (node_frame (rs := []) (fun a _ => (m3 a).trans (m2 a)) n1 (by omega) (by simp)) (by omega) (by crng; omega)
  · rw [e16, c0, v10]
    apply BitVec.eq_of_toNat_eq; simp [auth0Strip]
  · rw [e16, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, c1, v11]; rfl
  · rw [v8, w12]; rfl

theorem start (img : RouteImage) {s : MachineState} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest} {F : Nat}
    (hF : Fr F) (hpc : s.pc = hsP 28) (h2 : s.getReg .x2 = BitVec.ofNat 64 F)
    (h20 : s.getReg .x20 = 3#64) (henv : Env s seed t3 gd) :
    ∃ t k c, k ≤ 750 ∧ c ≤ 750 ∧ ColdSteps s k c t ∧ t.pc = pc 0 ∧
      Sib t gd.pos F 3 (sibling gd.pos 3 t3.pair) ∧
      t.getReg .x8 = BitVec.ofNat 64 (auth0Strip 3 (sibling gd.pos 3 t3.pair)).2 ∧
      RegsPreserved allClob s t ∧ MemEqOutside [(0x10d0,0x10e0),(F+168,F+192)] s t := by
  have hl : 3 < 4 := by decide
  have hlfN := (pos_nums gd.pos hl).1
  obtain ⟨t1, s1, p1, lr1, r1, m1⟩ := start_run hl hpc h2 h20 henv
  have E1 := henv.same m1
  obtain ⟨n1,n2⟩ := sibling_at gd.pos hl E1.top.pair
  change NodeAt t1 (BitVec.ofNat 64 0x50000 + _) _ at n1
  rw [← BitVec.ofNat_add] at n1
  rw [if_pos rfl] at p1
  have n3 : lfN 3 (gd.pos.leafAt 3) < 2048 := lt_of_lt_of_le (lfN_lt 3 hl _ hlfN).1 (by decide)
  obtain ⟨t2, s2, p2, nr, v25, r2, m2⟩ := b3_run p1 n3 lr1.x23 n1
  have lr2 : LR t2 F 3 3 (topH 3) gd.pos := ⟨(r2 _ (by decide)).trans lr1.x2, (r2 _ (by decide)).trans lr1.x20, (r2 _ (by decide)).trans lr1.x21, (r2 _ (by decide)).trans lr1.x22,
      (r2 _ (by decide)).trans lr1.x23, v25, (r2 _ (by decide)).trans lr1.x27⟩
  obtain ⟨u,k,c,hk,hc,s3,p3,sb,v8,r3,m3⟩ := divide img hF hl lr2 (E1.same m2) p2 nr n2
  exact ⟨u,_,_, by omega, by omega, (s1.trans s2).trans s3, p3, sb,v8,
    (r1.trans r2 (c := allClob) (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide),
    fun b hb => (m3 b hb).trans ((m2 b).trans (m1 b))⟩

theorem descend (route : RouteImage) {i : Nat} {w : Selected} (hl : l < 3) (hF : Fr F)
    (hp : s.pc = 0x4e34#64) (sp : s.getReg .x2 = W F) (tag : Descend.Tagged s (l+1))
    (env : Env s seed t3 gd) (hi : i ≤ REJ_CAP)
    (win : WinAt s l i (htTree l gd.pos.nat) w)
    (ptr : cell s (Reopen.row l + 24) = W (heap l i)) :
    ∃ t k j, k ≤ 751 ∧ j ≤ 751 ∧ ColdSteps s k j t ∧
      t.pc = pc 0 ∧ Descend.Tagged t l ∧
      Sib t gd.pos F l (sibling gd.pos l w.pair) ∧
      t.getReg .x8 = W (auth0Strip l (sibling gd.pos l w.pair)).2 ∧ RegsPreserved allClob s t ∧
      MemEqOutside [(0x740400,0x740408),(0x10a0+16*l,0x10a0+16*l+16),(F+168,F+192)] s t :=
  Resume.descendTo _ (fun lr env pc nr mer => divide route hF (by omega) lr env pc nr mer)
    hl hF hp sp tag env hi win ptr


abbrev advanceR (l F : Nat) :=
  [(0x740400,0x740408),(0x10a0+16*l,0x10a0+16*l+16),(F+168,F+192)]

abbrev stepR (l i F : Nat) := (setupR l F ++ selectedR l i F) ++ advanceR l F
abbrev failedR (l F : Nat) := setupR l F ++ (TR.freshR l F ++ Failure.changes)

structure Linked (s : MachineState) (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest)
    (F n l : Nat) (cache : PrefixCache) (up : Node) : Prop where
  hp : s.pc = pc 0
  env : Env s seed t3 gd
  stage : Commit.Stage s n l cache
  sib : Sib s gd.pos F l up
  cr : s.getReg .x8 = W (auth0Strip l up).2

theorem advanceSafe (hl : l < 3) (fr : Fr F) (lo : 0xfcfb00+304 ≤ F) :
    ∀ a ∈ advanceR l F, Free a ∧ Commit.Disjoint a ∧ (a.2 ≤ 0x740300 ∨ 0x740400 ≤ a.1) ∧
      (a.2 ≤ 0x620000 ∨ 0x640000 ≤ a.1) := by
  have b := fr.num
  unfold advanceR
  crng
  unfold Free Commit.Disjoint RO_MS
  unfold RO_MS at b
  simp only
  omega

theorem saveAfter {B a : Nat} {q : Nat} (hl : l < 3) (hq : q < 4) (fr : Fr F) (lo : 0xfcfb00+304 ≤ F)
    (sv : Reopen.Saved s p q B a) (m : MemEqOutside (advanceR l F) s t) :
    Reopen.Saved t p q B a := by
  apply savedKeep sv
  intro j hj
  apply mem_nat m (by unfold Reopen.row; omega)
  intro x hx
  have := (advanceSafe hl fr lo x hx).2.2.1
  unfold Reopen.row
  omega

section
variable (img : ImageAt) (route : RouteImage)
include img route

/-- Select the child, then read the sibling from that selection. Only
after publication can the child's carry be used for the next search. -/
theorem step {B : Nat} (hl : l < 3) (fr : Fr F) (lo : 0xfcfb00+304 ≤ F)
    (h : Linked s seed t3 gd F n (l+1) cache up) (prev : Parent s gd.pos l B) :
    HybRun s (signTreeS (againU fullUP) seed gd.pos l up cache)
      (Hit.own l + 29*41438 + 29*751)
      (fun t o c => RegsPreserved allClob s t ∧ Cost c (Hit.own l + 30*42189) (Hit.blocks l) ∧
        match o with
        | none => MemEqOutside (failedR l F) s t ∧ Descend.Stopped t gd.pos n (l+1) cache
        | some (w,xs,c') => Linked t seed t3 gd F n l c' (sibling gd.pos l w.pair) ∧
           Descend.Tagged t l ∧
           ∃ i, i ≤ n ∧ MemEqOutside (stepR l i F) s t ∧
             Descend.Stored t gd.pos t3 l i 0x1260 w xs ∧
             Reopen.Saved t gd.pos (l+1) B (recordAt l i+8)) := by
  have y := selectLayer img hl fr lo h.hp h.env h.stage h.sib.lr h.cr prev
  rw [← bind_pure (signTreeS (againU fullUP) seed gd.pos l up cache)]
  refine HybRun.bind_flat y ?_
  rintro u o c ⟨r,cost,out⟩ _
  have pay {c0 : ExecCost} {k : Nat} (hk : k ≤ 751) (h0 : Retry.H.CS c0 k) :
      Cost (c.add c0) (Hit.own l + 30*42189) (Hit.blocks l) := by
    refine cost_mono (cost_add cost (Retry.H.cost_hst h0)) ?_ le_rfl
    clear * - hk
    omega
  rcases o with _|⟨w,xs,c'⟩
  · exact Retry.H.hdone (PSteps.refl u) (fun c0 h0 => ⟨r,pay (k := 0) (by decide) h0,out⟩) (by omega)
  obtain ⟨pu,st,act,fine,e,tg,i,hi,win,m,sv,parent⟩ := out
  have bound := hi.trans st.bound
  obtain ⟨t,k,j,hk,hj,z,pt,tag,sib,cr,rt,mt⟩ := descend route hl fr pu
    ((r _ (by decide)).trans h.sib.lr.x2) tg e bound win sv.heap
  have sf := advanceSafe hl fr lo
  have keep := fun a ha => (sf a ha).2.1
  refine Retry.H.hdone z (fun c0 h0 => ⟨r.trans rt (fun _ x => x) (fun _ x => x),pay hk h0,
    ⟨pt,e.frame mt (fun a ha => (sf a ha).1),st.frame mt keep,sib,cr⟩,tag,i,hi,combined m mt,
    ⟨bound,Commit.keepWin hl bound mt (fun a ha => (keep a ha).2.2) win,saveAfter hl (by omega) fr lo sv mt,
      TreeT.Live.preserve hl act ?_,sib.rem,fine⟩,saveAfter hl (by omega) fr lo parent mt⟩) (by omega)
  intro a ha hb
  obtain ⟨low,high,_⟩ := TreeT.Live.bounds hl
  exact mt a (fun x hx => by have := (sf x hx).2.2.2; omega)
end

variable {j q a : Nat} {xs : Active} {w : Selected}

/-- A lower selection may append to its own record array, even at the
same numeric index as a saved upper selection. -/
theorem olderWin (hl : l < 3) (hq : q < 3) (lt : l < q) (hi : i ≤ REJ_CAP) (hj : j ≤ REJ_CAP)
    (fr : Fr F) (lo : 0xfcfb00+304 ≤ F) (win : WinAt s q j a w)
    (m : MemEqOutside (stepR l i F) s t) : WinAt t q j a w := by
  obtain ⟨_,_,_,len,low,_,room,_,high,eq⟩ := Commit.layout hq hj
  have ext := Commit.extent hq j
  have hi' := (record_room hj).2.2.2.2.2.2
  have dis : ∀ z ∈ stepR l i F,
      (z.2 ≤ heap q j ∨ heap q j + 64 * 2 ^ htHeight q ≤ z.1) ∧
      (z.2 ≤ recordAt q j ∨ recordAt q j + 184 ≤ z.1) := by
    intro z hz
    rcases List.mem_append.mp hz with h|h
    · rcases List.mem_append.mp h with h|h
      · have := (setup_safe hl fr lo z h).2.2.2
        omega
      · rcases List.mem_append.mp h with h|h
        · have := (Descend.fresh_safe hl fr lo z h).1.2.2
          omega
        · exact Commit.apart hl hq hi hj (.inl (by omega)) z h
    · have := (advanceSafe hl fr lo z h).2.1.2.2
      omega
  refine ⟨win.bound,(mem_nat m (by omega) fun z hz => by have := (dis z hz).2; omega).trans win.key,
    pair_frame (by omega) (by omega) win.pair m (fun z hz => (dis z hz).1),win.size,
    fun c hc => ⟨(win.digit c hc).1,?_⟩⟩
  exact (mem_nat m (by omega) fun z hz => by have := (dis z hz).2; omega).trans (win.digit c hc).2

def Below (z : Nat × Nat) (l : Nat) :=
  (z.2 ≤ 0x620000 ∨ 0x640000 ≤ z.1 ∨ z.2 ≤ activeBase (l+1)) ∧
  (z.2 ≤ 0x10a0+16*(l+1) ∨ 0x10e0 ≤ z.1) ∧
  (z.2 ≤ Reopen.row (l+2) ∨ 0x740400 ≤ z.1)

theorem below (hl : l < 3) (hi : i ≤ REJ_CAP) (_fr : Fr F) (lo : 0xfcfb00+304 ≤ F) :
    ∀ z ∈ stepR l i F, Below z l := by
  obtain ⟨al,ah,_⟩ := TreeT.Live.bounds hl
  obtain ⟨_,_,_,_,low,_,room,_,_,_⟩ := Commit.layout hl hi
  unfold stepR setupR selectedR advanceR
  simp only [TR.freshR,TR.finishR,uMem,List.cons_append,List.nil_append,ADDR_UB,MS_STATE,RETRY_END,
    Commit.ranges,Commit.counter,Reopen.row]
  crng
  unfold Below Reopen.row
  simp only
  omega

theorem olderSaved (hl : l < 3) (hq : q < 4) (lt : l+1 < q) (hi : i ≤ REJ_CAP)
    (fr : Fr F) (lo : 0xfcfb00+304 ≤ F) (sv : Reopen.Saved s p q H a)
    (m : MemEqOutside (stepR l i F) s t) : Reopen.Saved t p q H a := by
  refine savedKeep sv ?_
  intro b hb
  apply mem_nat m (by unfold Reopen.row; omega)
  intro z hz
  have h := (below hl hi fr lo z hz).2.2
  unfold Reopen.row at *
  omega

theorem older {b : Nat} (hl : l < 3) (hq : q < 3) (lt : l < q) (hi : i ≤ REJ_CAP)
    (fr : Fr F) (lo : 0xfcfb00+304 ≤ F) (old : Descend.Stored s p t3 q j a w xs)
    (m : MemEqOutside (stepR l i F) s t) (sv : Reopen.Saved t p q (heap q j) b) :
    Descend.Stored t p t3 q j b w xs := by
  have dis := below hl hi fr lo
  refine ⟨old.bound,olderWin hl hq lt hi old.bound fr lo old.win m,sv,
    TreeT.Live.preserve hq old.active ?_,w2_frame (by omega) m old.carry ?_,old.fine⟩
  · intro addr ha hb
    obtain ⟨al,ah,_⟩ := TreeT.Live.bounds hq
    have le : activeBase (l+1) ≤ activeBase q := by
      interval_cases l <;> interval_cases q <;> first | omega | decide
    exact m addr fun z hz => by have := (dis z hz).1; omega
  · intro z hz
    have := (dis z hz).2.1
    omega

/-- The descent preserves the call frame, path cursor, salt, sparse slots,
and high carry. Publication is bounded by the current attempt number. -/
def area (F n : Nat) : List (Nat × Nat) :=
  [(0x1000,0x1060),(0x1070,0x1090),(0x10a0,0x10d0),(0x1240,0x1310),
   (0x1600,0x1780),(0x1800,0x1fd0),(0x2000,0x3540),(0x3600,0x38d0),
   (0x4000,0x41a0),(0x4500,0x4540),(ADDR_UB,ADDR_UB+0xb8),(0x5c00,0x6328),
   (0x5c200,0x5c600),(0x60000,0x87400),(0xa0000,0xf0000),(0x100000,0x750000),
   (0x800000,base (n+1)),(F-304,F),(F+104,F+152),(F+168,F+224)]

theorem widenStep (hl : l < 3) (hi : i ≤ n)
    (m : MemEqOutside (stepR l i F) s t) : MemEqOutside (area F n) s t := by
  obtain ⟨al,ah,_⟩ := TreeT.Live.bounds hl
  have ext := Commit.extent hl i
  have len : htL (l+1) ≤ 22 := by interval_cases l <;> decide
  have b : base (i+1) ≤ base (n+1) ∧ 0x800000 ≤ base i := by unfold base; omega
  apply m.mono
  intro a ha
  unfold area at ha
  simp only [stepR,setupR,selectedR,advanceR,TR.freshR,TR.finishR,uMem,List.cons_append,
    List.nil_append,ADDR_UB,MS_STATE,RETRY_END,Commit.ranges,Commit.counter,Reopen.row] at ha ⊢
  crngat ha
  omega

theorem widenFail (hl : l < 3) (m : MemEqOutside (failedR l F) s t) :
    MemEqOutside (area F n) s t := by
  obtain ⟨al,ah,_⟩ := TreeT.Live.bounds hl
  apply m.mono
  intro a ha
  unfold area at ha
  simp only [failedR,setupR,TR.freshR,TR.finishR,uMem,List.cons_append,
    List.nil_append,ADDR_UB,MS_STATE,RETRY_END,Failure.changes,Reopen.row] at ha ⊢
  crngat ha
  omega

structure Span (F n : Nat) (s t : MachineState) (c : ExecCost) (A B : Nat) : Prop where
  regs : RegsPreserved allClob s t
  mem : MemEqOutside (area F n) s t
  price : Cost c A B

variable {u : MachineState} {c d : ExecCost} {A B C D : Nat}
theorem Span.trans (x : Span F n s t c A B) (y : Span F n t u d C D) :
    Span F n s u (c.add d) (A+C) (B+D) :=
  ⟨x.regs.trans y.regs (fun _ z => z) (fun _ z => z),
    fun a ha => (y.mem a ha).trans (x.mem a ha),cost_add x.price y.price⟩

theorem Span.extend (x : Span F n s t c A B) (C D : Nat) {c0 : ExecCost} (h0 : Retry.H.CS c0 0) :
    Span F n s t (c.add c0) (A+C) (B+D) :=
  ⟨x.regs,x.mem,cost_mono (cost_add x.price (Retry.H.cost_hst h0)) (by omega) (by omega)⟩

structure Chosen where
  w0 : Selected
  w1 : Selected
  w2 : Selected
  a0 : Active
  a1 : Active
  a2 : Active
  cache : PrefixCache

structure AtF (s : MachineState) (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest)
    (F n : Nat) (x : Chosen) : Prop where
  link : Linked s seed t3 gd F n 0 x.cache (sibling gd.pos 0 x.w0.pair)
  tag : Descend.Tagged s 0
  rows : ∃ i0 i1 i2,
    Descend.Stored s gd.pos t3 0 i0 0x1260 x.w0 x.a0 ∧
    Descend.Stored s gd.pos t3 1 i1 (recordAt 0 i0+8) x.w1 x.a1 ∧
    Descend.Stored s gd.pos t3 2 i2 (recordAt 1 i1+8) x.w2 x.a2 ∧
    Reopen.Saved s gd.pos 3 (topH 3) (recordAt 2 i2+8)

def walk (seed : BitVec 128) (t3 : Scheme.Top) (p : HTPos) (c : PrefixCache) :
    OracleComp HashSpec (PrefixCache ⊕ Chosen) := do
  let some (w2,a2,c2) ← signTreeS (againU fullUP) seed p 2 (sibling p 3 t3.pair) c
    | return .inl (c.mark p 3)
  let some (w1,a1,c1) ← signTreeS (againU fullUP) seed p 1 (sibling p 2 w2.pair) c2
    | return .inl (c2.mark p 2)
  let some (w0,a0,c0) ← signTreeS (againU fullUP) seed p 0 (sibling p 1 w1.pair) c1
    | return .inl (c1.mark p 1)
  return .inr ⟨w0,w1,w2,a0,a1,a2,c0⟩

def own (l : Nat) := Hit.own l + 30*42189
def fuel (l : Nat) := Hit.own l + 29*41438 + 29*751
def walkOwn := own 2 + (own 1 + (own 0 + 0))
def walkBlocks := Hit.blocks 2 + (Hit.blocks 1 + (Hit.blocks 0 + 0))
def walkFuel := fuel 2 + (fuel 1 + (fuel 0 + 0))
def Rejected (s : MachineState) (n : Nat) (c : PrefixCache) :=
  s.pc = hsP 243 ∧ s.getReg .x10 = 0#64 ∧ PrefixAt s (n+1) c

set_option maxHeartbeats 650000 in
/-- Each prefix is charged once. A failed layer exits immediately with
the preceding wins still present. On success all three slots survive. -/
theorem walkRun (img : ImageAt) (route : RouteImage) (fr : Fr F) (lo : 0xfcfb00+304 ≤ F)
    (h : Linked s seed t3 gd F n 3 cache (sibling gd.pos 3 t3.pair)) :
    HybRun s (walk seed t3 gd.pos cache) walkFuel (fun t o c =>
      Span F n s t c walkOwn walkBlocks ∧
      match o with
      | .inl c' => Rejected t n c'
      | .inr x => AtF t seed t3 gd F n x) := by
  unfold walk walkFuel walkOwn walkBlocks
  have two := step img route (B := topH 3) (l := 2) (by decide) fr lo h rfl
  refine HybRun.bind_flat (m₂ := fuel 1 + (fuel 0 + 0)) two ?_
  rintro u o c ⟨r2,cost2,out⟩ _
  rcases o with _|⟨w2,a2,c2⟩
  · have x : Span F n s u c (own 2) (Hit.blocks 2) := ⟨r2,widenFail (by decide) out.1,cost2⟩
    exact Retry.H.hdone (PSteps.refl u) (fun c0 h0 => ⟨x.extend _ _ h0,out.2⟩) (by omega)
  obtain ⟨hu,_,i2,b2,m2,st2,top⟩ := out
  have x : Span F n s u c (own 2) (Hit.blocks 2) := ⟨r2,widenStep (by decide) b2 m2,cost2⟩
  have one := step img route (B := heap 2 i2) (l := 1) (by decide) fr lo hu st2.saved
  refine HybRun.bind_flat (m₂ := fuel 0 + 0) one ?_
  rintro v o d ⟨r1,cost1,out⟩ _
  rcases o with _|⟨w1,a1,c1⟩
  · have y : Span F n u v d (own 1) (Hit.blocks 1) := ⟨r1,widenFail (by decide) out.1,cost1⟩
    exact Retry.H.hdone (PSteps.refl v) (fun c0 h0 => ⟨x.trans (y.extend _ _ h0),out.2⟩) (by omega)
  obtain ⟨hv,_,i1,b1,m1,st1,sv2⟩ := out
  have y : Span F n u v d (own 1) (Hit.blocks 1) := ⟨r1,widenStep (by decide) b1 m1,cost1⟩
  have bi1 := b1.trans h.stage.bound
  have st2' := older (by decide) (by decide) (by decide) bi1 fr lo st2 m1 sv2
  have top' := olderSaved (by decide) (by decide) (by decide) bi1 fr lo top m1
  have zero := step img route (B := heap 1 i1) (l := 0) (by decide) fr lo hv st1.saved
  refine HybRun.bind_flat (m₂ := 0) zero ?_
  rintro t o e ⟨r0,cost0,out⟩ _
  rcases o with _|⟨w0,a0,c0⟩
  · have z : Span F n v t e (own 0) (Hit.blocks 0) := ⟨r0,widenFail (by decide) out.1,cost0⟩
    exact Retry.H.hdone (PSteps.refl t) (fun c0 h0 => ⟨x.trans (y.trans (z.extend 0 0 h0)),out.2⟩) (by omega)
  obtain ⟨ht,tag,i0,b0,m0,st0,sv1⟩ := out
  have z : Span F n v t e (own 0) (Hit.blocks 0) := ⟨r0,widenStep (by decide) b0 m0,cost0⟩
  have bi0 := b0.trans h.stage.bound
  have st1' := older (by decide) (by decide) (by decide) bi0 fr lo st1 m0 sv1
  have sv2' := olderSaved (by decide) (by decide) (by decide) bi0 fr lo st2'.saved m0
  have st2'' := older (by decide) (by decide) (by decide) bi0 fr lo st2' m0 sv2'
  have top'' := olderSaved (by decide) (by decide) (by decide) bi0 fr lo top' m0
  exact Retry.H.hdone (PSteps.refl t) (fun c0 h0 => ⟨x.trans (y.trans (z.extend 0 0 h0)),
    ⟨ht,tag,i0,i1,i2,st0,st1',st2'',top''⟩⟩) (by omega)


variable {x : Chosen} {r : MRVal}

theorem offerKeep {a : Nat} {xs : Active} {w : Selected} (hl : l < 3)
    (fr : Fr F) (lo : 0xfcfb00+304 ≤ F) (h : Descend.Stored s p t3 l i a w xs)
    (m : MemEqOutside (Offer.offerR F p.uLog) s t) : Descend.Stored t p t3 l i a w xs := by
  have safe := Descend.offer_safe fr lo p
  have ⟨_,_,_,hu,hd,_⟩ := pos_nums p (l := 0) (by decide)
  unfold pEnd at hd
  refine ⟨h.bound,Commit.keepWin hl h.bound m (fun a ha => (safe a ha).1.2.2) h.win,
    hold (by omega) h.saved m (fun a ha => (safe a ha).2.2),TreeT.Live.preserve hl h.active ?_,
    w2_frame (by omega) m h.carry ?_,h.fine⟩
  · intro a ha hb
    have := TreeT.Live.bounds hl
    exact m a (by unfold Offer.offerR slotA mnodeA ADDR_UB MS_STATE; crng; omega)
  · unfold Offer.offerR slotA mnodeA ADDR_UB MS_STATE
    crng
    omega

def topRem (s : MachineState) (p : HTPos) (t3 : Scheme.Top) :=
  W2At s (ADDR_CARRY + W (16*(3+1))) (auth0Strip 3 (sibling p 3 t3.pair)).1

structure Inputs (s : MachineState) (p : HTPos) (t3 : Scheme.Top) (F : Nat) : Prop where
  pt : PT s F (laySlot p 0)
  top : SparseCacheAt s t3
  rem : topRem s p t3

theorem Inputs.keep (fr : Fr F) (lo : 0xfcfb00+304 ≤ F) (hn : n ≤ REJ_CAP)
    (h : Inputs s p t3 F) (m : MemEqOutside (area F n) s t) : Inputs t p t3 F := by
  have b := fr.num
  have hi := (record_room hn).2.2.2.2.2.2
  refine ⟨h.pt.frame m (by omega) ?_, h.top.frame ?_,
    w2_frame (l := 3) (by decide) m h.rem ?_⟩
  · unfold area ADDR_UB; crng; omega
  · rintro a ⟨ha,hb⟩
    exact m a (by unfold area ADDR_UB; crng; omega)
  · unfold area ADDR_UB; crng; omega

theorem widenOffer (p : HTPos)
    (m : MemEqOutside (Offer.offerR F p.uLog ++ Failure.changes) s t) :
    MemEqOutside (area F n) s t := by
  have ⟨_,_,_,hu,hd,_⟩ := pos_nums p (l := 0) (by decide)
  unfold pEnd at hd
  apply m.mono
  intro a ha
  unfold area at ha
  simp only [Offer.offerR,slotA,mnodeA,Failure.changes,List.cons_append,List.nil_append,ADDR_UB,MS_STATE] at ha ⊢
  crngat ha
  omega

theorem offer {KB BB : Nat} (bg : Offer.ColdBgsSpec KB BB) (img : ImageAt) (fr : Fr F) (lo : 0xfcfb00+304 ≤ F)
    (h : AtF s seed t3 gd F n x) :
    HybRun s (ftsOfferU (againU fullUP) seed gd (sibling gd.pos 0 x.w0.pair))
      (29*2 + (KB + 2000 + 29*22))
      (fun t o c => Span F n s t c (KB + 2000 + 30*24) (BB+1) ∧
        match o with
        | none => Rejected t n (x.cache.mark gd.pos 0)
        | some (f,ds) => MemEqOutside (Offer.offerR F gd.pos.uLog) s t ∧
          t.pc = Reopen.entry 0 ∧ FtsInMem t gd f ∧ Got t 0 0 ds ∧ SgTop.FtsFine gd.pos.uLog f) := by
  have a := h.link
  obtain ⟨u,z,pu,r,m⟩ := dispatch img (l := 0) a.hp (by decide) a.sib.lr.x20
  have same : MemEqOutside [] s u := fun a _ => m a
  have lr := a.sib.lr.keep (t := u) (fun d _ => r d)
  have st := a.stage.frame same (by simp)
  have run := Descend.offer (up := sibling gd.pos 0 x.w0.pair) bg fr lo pu (a.env.same m) lr
    ((r _).trans a.cr) st ((m _).trans h.tag)
  refine Retry.H.hrun (k := 2) (cyc := 2) z (run.conseq le_rfl ?_) le_rfl
  rintro t o c ⟨rt,cost,out⟩ _ c0 h0
  have pay : Cost (c0.add c) (KB + 2000 + 30*24) (BB+1) :=
    cost_mono (Retry.H.cost_pre h0 cost) (by omega) le_rfl
  have regs : RegsPreserved allClob s t := fun a ha => (rt a ha).trans (r a)
  rcases o with _|⟨f,ds⟩
  · exact ⟨⟨regs,widenOffer gd.pos (fun a ha => (out.1 a ha).trans (m a)),pay⟩,out.2⟩
  have mem : MemEqOutside (Offer.offerR F gd.pos.uLog) s t := fun a ha => (out.1 a ha).trans (m a)
  exact ⟨⟨regs,widenOffer gd.pos (fun a ha => mem a fun b hb => ha b (List.mem_append_left _ hb)),pay⟩,
    mem,out.2⟩

def after (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest) (r : MRVal) (x : Chosen) :
    OracleComp HashSpec (PrefixCache ⊕ Sig) := do
  let some (f,ds) ← ftsOfferU (againU fullUP) seed gd (sibling gd.pos 0 x.w0.pair)
    | return .inl (x.cache.mark gd.pos 0)
  let o ← signTopM seed t3 gd.pos x.w2.word
  return .inr (encodeSig (mkSig r gd.pos f (Reopen.layers gd.pos x.w0 x.w1 x.w2 x.a0 x.a1 x.a2 ds o)))

def core (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest) (r : MRVal) (cache : PrefixCache) :
    OracleComp HashSpec (PrefixCache ⊕ Sig) := do
  match ← walk seed t3 gd.pos cache with
  | .inl c => return .inl c
  | .inr x => after seed t3 gd r x

theorem attempt_eq :
    signAttemptS searchP (againU fullUP) seed t3 r gd cache =
      if cache.failed gd.pos then pure (.inl cache) else core seed t3 gd r cache := by
  simp only [signAttemptS,core,walk,bind_assoc]
  split
  · rfl
  · congr 1
    funext a
    rcases a with _|⟨w2,a2,c2⟩
    · simp
    simp only [bind_assoc]
    congr 1
    funext b
    rcases b with _|⟨w1,a1,c1⟩
    · simp
    simp only [bind_assoc]
    congr 1
    funext d
    rcases d with _|⟨w0,a0,c0⟩ <;> simp only [pure_bind]; rfl

def finalArea (F n : Nat) := (F+160,F+168) :: area F n
structure Result (s t : MachineState) (F n : Nat) (t3 : Scheme.Top) (gd : GoodDigest)
    (r : MRVal) (out : PrefixCache ⊕ Sig) (c : ExecCost) (A B : Nat) : Prop where
  regs : RegsPreserved allClob s t
  mem : MemEqOutside (finalArea F n) s t
  cost : Cost c A B
  branch : match out with
    | .inl cache => Rejected t n cache
    | .inr sig => t.pc = hsP 242 ∧
        ∃ f o, SgTop.FtsFine gd.pos.uLog f ∧ (∀ l < 4, SgTop.Fine t3 gd.pos l (o l)) ∧
          FtsInMem t gd f ∧ (∀ l < 4, LayerInMem t gd.pos l (o l)) ∧
          sig = encodeSig (mkSig r gd.pos f o)

theorem finalFrame (m : MemEqOutside (area F n) s t) : MemEqOutside (finalArea F n) s t :=
  fun a ha => m a (fun b hb => ha b (List.mem_cons_of_mem _ hb))

theorem openFrame (p : HTPos) (m : MemEqOutside (Reopen.writes p 0 F) s t) :
    MemEqOutside (finalArea F n) s t := by
  apply m.mono
  intro a ha
  have b := rgn p (l := 0) (by decide)
  unfold finalArea area at ha
  unfold Reopen.writes
  crngat ha
  simp only [slotA,mnodeA,htChainOff] at b ⊢
  omega

def afterFuel (KB : Nat) := (29*2 + (KB + 2000 + 29*22)) + (Reopen.RTP_K + 0)
def afterOwn (KB : Nat) := KB + 2000 + 30*24 + (Reopen.RTP_K + 0)
def afterBlocks (BB : Nat) := BB+1+(154+0)

theorem fuel_le (KB : Nat) : walkFuel ≤ walkOwn ∧ afterFuel KB ≤ afterOwn KB := by
  unfold walkFuel walkOwn fuel own afterFuel afterOwn; omega

theorem afterRun {KB BB : Nat} (bg : Offer.ColdBgsSpec KB BB) (img : ImageAt) (fr : Fr F) (lo : 0xfcfb00+304 ≤ F)
    (h : AtF s seed t3 gd F n x) (inp : Inputs s gd.pos t3 F) :
    HybRun s (after seed t3 gd r x) (afterFuel KB) (fun t o c =>
      Result s t F n t3 gd r o c (afterOwn KB) (afterBlocks BB)) := by
  unfold after afterFuel afterOwn afterBlocks
  refine HybRun.bind_flat (m₂ := Reopen.RTP_K+0) (offer bg img fr lo h) ?_
  rintro u o c ⟨span,out⟩ _
  rcases o with _|⟨f,ds⟩
  · exact Retry.H.hdone (PSteps.refl u) (fun c0 h0 => ⟨span.regs,finalFrame span.mem,(span.extend (Reopen.RTP_K+0) (154+0) h0).price,out⟩)
      (by omega)
  obtain ⟨m,pu,fm,got,fine⟩ := out
  obtain ⟨i0,i1,i2,h0,h1,h2,sv⟩ := h.rows
  have sf := Descend.offer_safe fr lo gd.pos
  have e := h.link.env.frame m (fun a ha => (sf a ha).2.1)
  have sp := (span.regs _ (by decide)).trans h.link.sib.lr.x2
  have io := inp.keep fr lo h.link.stage.bound span.mem
  have run := Descend.reopen fr lo pu sp io.pt e io.top
    (offerKeep (by decide) fr lo h0 m) (offerKeep (by decide) fr lo h1 m) (offerKeep (by decide) fr lo h2 m)
    (hold (by decide) sv m (fun a ha => (sf a ha).2.2)) io.rem fm got
  refine HybRun.bind_flat (m₂ := 0) run ?_
  rintro t o d ⟨pt,hf,layers,ho,rt,mt,pay⟩ _
  have mem := openFrame (n := n) gd.pos mt
  exact Retry.H.hdone (PSteps.refl t) (fun c0 h0 => ⟨span.regs.trans rt (fun _ x => x) (fun _ x => x),
    fun a ha => (mem a ha).trans (finalFrame span.mem a ha),
    cost_mono (cost_add span.price (cost_add pay (Retry.H.cost_hst h0))) (by omega) (by omega),
    pt,f,Reopen.layers gd.pos x.w0 x.w1 x.w2 x.a0 x.a1 x.a2 ds o,fine,ho,hf,layers,rfl⟩) (by omega)

theorem coreRun {KB BB : Nat} (bg : Offer.ColdBgsSpec KB BB) (img : ImageAt) (route : RouteImage) (fr : Fr F)
    (lo : 0xfcfb00+304 ≤ F)
    (h : Linked s seed t3 gd F n 3 cache (sibling gd.pos 3 t3.pair))
    (inp : Inputs s gd.pos t3 F) :
    HybRun s (core seed t3 gd r cache) (walkFuel+afterFuel KB)
      (fun t o c => Result s t F n t3 gd r o c (walkOwn+afterOwn KB) (walkBlocks+afterBlocks BB)) := by
  unfold core
  refine HybRun.bind_flat (m₂ := afterFuel KB) (walkRun img route fr lo h) ?_
  rintro u o c ⟨span,out⟩ _
  rcases o with c'|x
  · exact Retry.H.hdone (PSteps.refl u) (fun c0 h0 => ⟨span.regs,finalFrame span.mem,(span.extend (afterOwn KB) (afterBlocks BB) h0).price,out⟩)
      (by omega)
  refine (afterRun (r := r) (x := x) bg img fr lo out (inp.keep fr lo h.stage.bound span.mem)).conseq le_rfl ?_
  rintro t o d ⟨rt,mt,price,br⟩ _
  exact ⟨span.regs.trans rt (fun _ x => x) (fun _ x => x),
    fun a ha => (mt a ha).trans (finalFrame span.mem a ha),cost_add span.price price,br⟩

variable {s0 : MachineState}

def callerR (s : MachineState) (n : Nat) :=
  [(80, 2856), (0x1000, 0x1060), (0x1070, 0x1090), (0x10a0, 0x10e0),
        (0x1240, 0x1310), (0x1360, 0x1378), (0x1600, 0x1780), (0x1800, 0x1fd0),
        (0x2000, 0x3540), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x4500, 0x4540),
        (ADDR_UB, ADDR_UB + 0xb8), (0x5c00, 0x6328), (0x5c200, 0x5c600),
        (0x60000, 0x87400), (0xa0000, 0xf0000), (0x100000, 0x750000),
        (0x800000, Retry.base (n + 1)), stk s 640]

/-- Per-attempt budget (ours): `30` cycles per guest instruction of the entry screen and start (`≤ 1100`), the walk and
    the F offer + reopen (`walkOwn + afterOwn KB`), and the restore (`17`); blocks as in 898; the successful pack
    (`PkSteps`, `≤ 65021` guest instructions with the restore) is charged `ATT_P` once. -/
def ATT_K (KB : Nat) : Nat := 30*1100 + (walkOwn + afterOwn KB) + 30*17
def ATT_B (BB : Nat) : Nat := walkBlocks + afterBlocks BB
def ATT_P : Nat := 30*65021

def Post (KB BB : Nat) (s : MachineState) (n : Nat) (t : MachineState) (out : PrefixCache ⊕ Sig) (c : ExecCost) :=
  Ret s t callerClob (callerR s n) ∧
  match out with
  | .inl cache' => t.getReg .x10 = 0#64 ∧ Retry.PrefixAt t (n + 1) cache' ∧ Cost c (ATT_K KB) (ATT_B BB)
  | .inr sig => t.getReg .x10 = 1#64 ∧ readBuffer t 80 S_BYTES = sig ∧ Cost c (ATT_K KB + ATT_P) (ATT_B BB)

structure Frame (s0 s : MachineState) (F n : Nat) : Prop where
  fr : Fr F
  lo : 0xfcfb00+304 ≤ F
  hn : n ≤ REJ_CAP
  initial : s0.getReg .x2 = W (F+224)
  sp : s.getReg .x2 = W F
  saved : Sv s0 s F
  regs : RegsPreserved (.x2::allClob) s0 s
  mem : MemEqOutside (callerR s0 n) s0 s

theorem Frame.extend {rs : List (Nat × Nat)} (h : Frame s0 s F n)
    (r : RegsPreserved allClob s t) (m : MemEqOutside rs s t)
    (sv : ∀ a ∈ rs, a.2 ≤ F ∨ F+104 ≤ a.1)
    (inc : MemEqOutside (callerR s0 n) s t) : Frame s0 t F n := by
  refine ⟨h.fr,h.lo,h.hn,h.initial,(r _ (by decide)).trans h.sp,?_,
    h.regs.trans r (fun _ x => x) (by decide),fun a ha => (inc a ha).trans (h.mem a ha)⟩
  intro i hi
  have b := h.fr.num
  exact (mem_nat m (by omega) (fun a ha => by have := sv a ha; omega)).trans (h.saved i hi)

theorem Frame.restore (h : Frame s0 s F n) (hp : s.pc = hsP 243) :
    ∃ t, ColdSteps s 17 17 t ∧ Ret s0 t callerClob (callerR s0 n) ∧
      t.getReg .x10 = s.getReg .x10 ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t,z,pc,flag,rg,mem⟩ := exitSpec s0 s F h.fr hp h.initial h.sp h.saved h.regs
  exact ⟨t,z,⟨pc,rg,fun a ha => (mem a).trans (h.mem a ha)⟩,flag,mem⟩

theorem Frame.safe (h : Frame s0 s F n) :
    ∀ a ∈ callerR s0 n, Free a ∧ (a.2 ≤ 0x1060 ∨ 0x1070 ≤ a.1) ∧
      (a.2 ≤ 0x1090 ∨ 0x10a0 ≤ a.1) := by
  have b := h.fr.num
  have hi := (record_room h.hn).2.2.2.2.2.2
  have bound : F+224 < 2^64 := by omega
  have ro : 0xfd0000 ≤ RO_MS := by decide
  unfold callerR
  simp only [stk,h.initial,W,bv_ofNat_toNat_of_lt bound,ADDR_UB,Free]
  crng
  all_goals omega

theorem Frame.env (h : Frame s0 s F n) (e : Env s0 seed t3 gd) : Env s seed t3 gd :=
  e.frame h.mem (fun a ha => (h.safe a ha).1)

theorem Frame.core (h : Frame s0 s F n) (reg : RegsPreserved allClob s t)
    (m : MemEqOutside (finalArea F n) s t) : Frame s0 t F n := by
  have b := h.fr.num
  have hi := (record_room h.hn).2.2.2.2.2.2
  have lo := h.lo
  have bound : F+224 < 2^64 := by omega
  apply h.extend reg m
  · unfold finalArea area ADDR_UB; crng; omega
  · apply m.mono
    intro a ha
    unfold callerR at ha
    simp only [stk,h.initial,W,bv_ofNat_toNat_of_lt bound] at ha
    unfold finalArea area
    crngat ha
    omega

theorem screenRun (ret : Return.ImageAt) (hp : s.pc = SG_PC_ht_sign)
    (env : Env s seed t3 gd) (top : SparseCacheAt s t3) (stack : StackSign s 640)
    (hi : (s.getReg .x2).toNat ≤ RO_MS) (hn : n ≤ REJ_CAP) (pref : PrefixAt s n cache) :
    ∃ t F k j, k ≤ 350 ∧ j ≤ 500 ∧ ColdSteps s k j t ∧ Frame s t F n ∧
      PT t F (laySlot gd.pos 0) ∧ SparseCacheAt t t3 ∧ Commit.Stage t n 3 cache ∧
      if cache.failed gd.pos then t.pc = hsP 243 ∧ t.getReg .x10 = 0#64
      else t.pc = hsP 28 ∧ t.getReg .x20 = 3#64 := by
  let F := (s.getReg .x2).toNat - 224
  have b := stack.2
  have eq : (s.getReg .x2).toNat = F+224 := by unfold F; omega
  have ini : s.getReg .x2 = W (F+224) := by rw [← eq,W,BitVec.ofNat_toNat]; simp
  have low : 0xfcfb00+304 ≤ F := by omega
  have fr : Fr F := ⟨by have := stack.1.1; omega,by have := stack.1.2.1; unfold VM_HI; omega,by omega⟩
  have a := fr.num
  obtain ⟨u,z,pu,sp,sv,pt,rg,m⟩ := TR.beforeScreen hp fr.f8 (by omega) ini
    (SgTop.uLog_le gd.pos).2 env.gd.uLog (by omega)
  have e := env.frame m (by unfold Free; crng; omega)
  have pr := Commit.frame pref m (by unfold Commit.Disjoint; crng; omega)
  obtain ⟨t,k,j,hk,hj,y,r,mt,st,out⟩ := Return.enter ret pu e.gd hn pr
  have mem : MemEqOutside [(F,F+168)] s t := fun v hv => (mt v).trans (m v hv)
  refine ⟨t,F,_,_,by show 27+k ≤ 350; omega,by show 27+j ≤ 500; omega,z.trans y,
    ⟨fr,low,hn,ini,(r _ (by decide)).trans sp,fun i h => (mt _).trans (sv i h),
    rg.trans r (by decide) (by decide),?_⟩,(mt _).trans pt,top.frame ?_,st,out⟩
  · apply mem.mono
    intro w hw
    unfold callerR at hw
    simp only [stk,eq] at hw
    crngat hw
    omega
  · rintro w ⟨h1,h2⟩
    exact mem w (by crng; omega)

theorem startRun (route : RouteImage) (h : Frame s0 s F n) (env : Env s0 seed t3 gd)
    (pt : PT s F (laySlot gd.pos 0)) (top : SparseCacheAt s t3) (st : Commit.Stage s n 3 cache)
    (hp : s.pc = hsP 28) (tag : s.getReg .x20 = 3#64) :
    ∃ t k j, k ≤ 750 ∧ j ≤ 750 ∧ ColdSteps s k j t ∧ Frame s0 t F n ∧
      Linked t seed t3 gd F n 3 cache (sibling gd.pos 3 t3.pair) ∧ Inputs t gd.pos t3 F := by
  obtain ⟨t,k,j,hk,hj,z,pc,sib,cr,rg,m⟩ := start route h.fr hp h.sp tag (h.env env)
  have b := h.fr.num
  have low := h.lo
  have bound : F+224 < 2^64 := by omega
  have frame := h.extend rg m (by crng; omega) (by
    apply m.mono
    intro a ha
    unfold callerR at ha
    simp only [stk,h.initial,W,bv_ofNat_toNat_of_lt bound] at ha
    crngat ha
    omega)
  refine ⟨t,k,j,hk,hj,z,frame,⟨pc,frame.env env,st.frame m ?_,sib,cr⟩,
    pt.frame m (by omega) (by crng; omega),top.frame ?_,sib.rem⟩
  · unfold Commit.Disjoint; crng; omega
  · rintro a ⟨h1,h2⟩
    exact m a (by crng; omega)

theorem Frame.reject (h : Frame s0 s F n) (bad : Rejected s n cache) :
    ∃ t, ColdSteps s 17 17 t ∧ Ret s0 t callerClob (callerR s0 n) ∧
      t.getReg .x10 = 0#64 ∧ PrefixAt t (n+1) cache := by
  obtain ⟨t,z,ret,flag,mem⟩ := h.restore bad.1
  exact ⟨t,z,ret,flag.trans bad.2.1,Commit.frame (rs := []) bad.2.2
    (fun a _ => mem a) (by simp)⟩

theorem Frame.pack {f : FtsOut} {o : Nat → LayerOut} (h : Frame s0 s F n)
    (ret : Return.ImageAt) (env : Env s0 seed t3 gd)
    (r0 : s0.getMem ADDR_R97 = r.extractLsb' 0 64)
    (r1 : s0.getMem (ADDR_R97 + 8#64) = (r.extractLsb' 64 SALT_HI).setWidth 64)
    (carry : W2At s0 ADDR_CARRY (authTopStrip (topSib t3 gd.pos.lf3.val)).1)
    (hp : s.pc = hsP 242) (hf : SgTop.FtsFine gd.pos.uLog f)
    (ho : ∀ l < 4, SgTop.Fine t3 gd.pos l (o l)) (fm : FtsInMem s gd f)
    (lm : ∀ l < 4, LayerInMem s gd.pos l (o l)) :
    ∃ t k j, k ≤ 65021 ∧ j ≤ 65021 ∧ PkStub.PkSteps s k j t ∧
      Ret s0 t callerClob (callerR s0 n) ∧ t.getReg .x10 = 1#64 ∧
      readBuffer t 80 S_BYTES = encodeSig (mkSig r gd.pos f o) := by
  have salt (a : Word) (ha : 0x1060 ≤ a.toNat ∧ a.toNat < 0x1070) := h.mem a
    (fun v hv => by have := (h.safe v hv).2.1; omega)
  have up (a : Word) (ha : 0x1090 ≤ a.toNat ∧ a.toNat < 0x10a0) := h.mem a
    (fun v hv => by have := (h.safe v hv).2.2; omega)
  obtain ⟨u,k,j,hk,hj,z,pu,flag,rg,m,buf⟩ := Return.success (r := r) ret hp h.fr h.sp (h.env env)
    ((salt _ (by decide)).trans r0) ((salt _ (by decide)).trans r1)
    ⟨(up _ (by decide)).trans carry.1,(up _ (by decide)).trans carry.2⟩ hf ho fm lm
  have b := h.fr.num
  have bound : F+224 < 2^64 := by omega
  have sp : (s.getReg .x2).toNat = F := by rw [h.sp,W,bv_ofNat_toNat_of_lt (by omega)]
  have fr := h.extend (rg.mono (by decide)) m (by simp only [stk,sp]; crng; omega) (by
    apply m.mono
    intro a ha
    unfold callerR at ha
    simp only [stk,h.initial,W,bv_ofNat_toNat_of_lt bound] at ha
    simp only [stk,sp]
    crngat ha
    omega)
  obtain ⟨t,y,rt,x,mem⟩ := fr.restore pu
  refine ⟨t,k+17,j+17,by omega,by omega,z.tc y,rt,x.trans flag,?_⟩
  rw [← buf]
  simp only [readBuffer,MachineState.getByte,mem]

theorem finish {KB BB kk : Nat} (hkk : kk ≤ 1100) (h : Frame s0 s F n)
    (ret : Return.ImageAt) (env : Env s0 seed t3 gd)
    (r0 : s0.getMem ADDR_R97 = r.extractLsb' 0 64)
    (r1 : s0.getMem (ADDR_R97 + 8#64) = (r.extractLsb' 64 SALT_HI).setWidth 64)
    (carry : W2At s0 ADDR_CARRY (authTopStrip (topSib t3 gd.pos.lf3.val)).1)
    {out : PrefixCache ⊕ Sig} {c : ExecCost}
    (post : Result s u F n t3 gd r out c (walkOwn+afterOwn KB) (walkBlocks+afterBlocks BB)) :
    HybRun u (pure out) (29*65021)
      (fun t o d => ∀ c0, Retry.H.CS c0 kk → Post KB BB s0 n t o (c0.add (c.add d))) := by
  have frame := h.core post.regs post.mem
  have br := post.branch
  rcases out with cache|sig
  · obtain ⟨t,z,rt,flag,pref⟩ := frame.reject br
    exact Retry.H.hdone z (fun d hd c0 h0 => ⟨rt,flag,pref,cost_mono (Retry.H.cost_pre h0 (cost_add post.cost (Retry.H.cost_hst hd)))
      (by unfold ATT_K; omega) (by unfold ATT_B; omega)⟩) (by omega)
  · obtain ⟨hp,f,o,hf,ho,fm,lm,eq⟩ := br
    obtain ⟨t,a,b,ha,hb,z,rt,flag,buf⟩ := frame.pack ret env r0 r1 carry hp hf ho fm lm
    exact Retry.H.pkdone z (fun d hd c0 h0 => ⟨rt,flag,buf.trans eq.symm,
      cost_mono (Retry.H.cost_pre h0 (cost_add post.cost (Retry.H.cost_hst hd))) (by unfold ATT_K ATT_P; omega)
        (by unfold ATT_B; omega)⟩) (by omega)

/-- All three code obligations are confined to the jumps and their destinations. -/
theorem attempt {KB BB : Nat} (bg : Offer.ColdBgsSpec KB BB) (ret : Return.ImageAt) (img : ImageAt)
    (route : RouteImage) : SparseHtSignSpecHyb (ATT_K KB) ATT_P (ATT_B BB) := by
  intro s seed t3 gd r n cache hp ro ms dg sk top sparse dp stack hi salt0 salt1 upper _ hn pref _
  let env : Env s seed t3 gd := ⟨ro,ms,dg,sk,top,dp⟩
  change HybRun s (signAttemptS searchP (againU fullUP) seed t3 r gd cache)
    (ATT_K KB + ATT_B BB + ATT_P) (Post KB BB s n)
  obtain ⟨u,F,k,j,hk,hj,z,h,pt,sp,st,out⟩ := screenRun ret hp env sparse stack hi hn pref
  rw [attempt_eq]
  by_cases b : cache.failed gd.pos = true <;> simp only [if_pos,if_neg,b,ite_true,ite_false] at out ⊢
  · obtain ⟨t,y,rt,flag,pref⟩ := h.reject (cache := cache) ⟨out.1,out.2,st.saved⟩
    exact Retry.H.hdone (z.trans y) (fun c0 h0 => ⟨rt,flag,pref,cost_mono (Retry.H.cost_hst h0) (by unfold ATT_K; omega)
      (Nat.zero_le _)⟩) (by unfold ATT_K; omega)
  · obtain ⟨v,a,d,ha,hd,y,fr,link,inp⟩ := startRun route h env pt sp st out.1 out.2
    rw [← bind_pure (core seed t3 gd r cache)]
    have fl := fuel_le KB
    refine Retry.H.hrun (m := (walkFuel+afterFuel KB)+29*65021) (z.trans y)
      (HybRun.bind_flat (m₂ := 29*65021) (coreRun bg img route fr.fr fr.lo link inp) ?_) ?_
    · rintro w o c post _
      exact finish (by omega) fr ret env salt0 salt1 upper post
    · unfold ATT_K ATT_P; omega

end ShrincsGolfCandidate.S2769.Machine.Retry.Lookup

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolfCandidate.S2769.Machine.Retry.Lookup (ATT_K ATT_B ATT_P)

/-- The sparse attempt from entry through restoration, conditional on the
screening, lookup and pack jumps and the two new code blocks. -/
theorem htSign_spec_of {KB BB : Nat} (bg : HtS.Offer.ColdBgsSpec KB BB) (ret : Retry.Return.ImageAt)
    (img : Retry.Lookup.ImageAt) (route : Retry.Lookup.RouteImage) :
    SparseHtSignSpecHyb (ATT_K KB) ATT_P (ATT_B BB) :=
  Retry.Lookup.attempt bg ret img route

open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 16000 in
/-- **`htSign_spec`** (our form): the signer screens failed prefixes at word 27, dispatches through the lookup helper
at word 87 and reaches the packer only on success at word 242; `bgs_sign` enters as FTS-G's `ColdBgsSpec KB BB`. -/
theorem htSign_spec {KB BB : Nat} (bg : HtS.Offer.ColdBgsSpec KB BB) :
    SparseHtSignSpecHyb (ATT_K KB) ATT_P (ATT_B BB) :=
  htSign_spec_of bg
    ⟨CodeAt.sub codeAt_SG_ht_sign 27 1 (by decide),
     CodeAt.sub codeAt_SG_ht_sign 242 1 (by decide), codeAt_SG_pack_tail⟩
    codeAt_SG_lookup (CodeAt.sub codeAt_SG_ht_sign 80 8 (by decide))

end ShrincsGolfCandidate.S2769.Machine
