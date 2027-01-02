-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.CalendarWindow
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.PricesCalendar
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.C4GatesFiniteRows
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.G2Adaptive
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.ThinningBernstein
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.TailFiniteSieve
import Std
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.SheetReserve
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.C4Tiers
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.C4DigestRate
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.SamplingFiber
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.RepricingCoverage
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.PinsChronology
import ShrincsGolfCandidate.CamusA156.Scheme.Security.TraceUniform
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.GuardedRoots
import ShrincsGolfCandidate.CamusA156.Scheme.Security.EarlyFalling
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.ThinningB1
import ShrincsGolfCandidate.CamusA156.Scheme.Security.FtsFrozen
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.C4GatesBridge
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
section
namespace A156.Episodes
open A156.Partition A156.Prices A156.Three A156.Two A156.Chronology A156.Geometry
open A156.Accepted A156.Sampling A156.Tail A156.Calendar
variable {p : Position} {q : Nat} (β : Books) (x : Layout p (q+1)) (k e : Nat)
theorem now_read (i : Fin (q+1)) :
  here k (route (x.1 i)) e=(mark β (readAt x i)).site e :=
 (site_serial k _ β (x.2.1 i) (rank 12 (fun w ↦ x.2.2.1 w i)) (x.2.2.2 i) e).symm
theorem bit_read (i : Fin (q+1)) :
  current k (route (x.1 i)) e=(mark β (readAt x i) |>.path e).val:=by
 unfold current wire
 rw [serial_step k _ (k+6+e)]
 have h:=serial_step k (route (x.1 i)) (k+6+e)
 rw [Nat.add_assoc k 6 e,Nat.add_assoc k (6+e) 1,route_serial,route_serial,walk] at h
 rw [show wire k (route (x.1 i)) (k+6+e)=(routeBit (tape (route (x.1 i))) (6+e)).val by
   rw [Nat.add_assoc];omega]
 change _=(routeBit (tape (route (x.1 i))) (6+e)).val
 omega
abbrev ExtraSite (p : Position):=Option (Pair p→ Nat)
def Act.record (a : Act) (k e : Nat) (z : ExtraSite p) : Stamp p :=
 let y := match a with
   | .idle=>z
   | .hold | .leave=>some (fun t ↦ here k t e)
   | .enter=>some (gateSite k e true)
   | .sign | .raw=>some (gateSite k e false)
 ⟨y,if a=.idle then none else some a.same⟩
def Meets (i : Fin q) (z : ExtraSite p) :=
 ∀ y,z=some y→ here k (route (x.1 i.succ)) e=y (route (x.1 0))
theorem recorded (i : Fin q) (z : ExtraSite p) (ok : Meets x k e i z)
   (a : Act) (w : At (mark β (rest x i)) (mark β (target x)) e a) :
   (a.record k e z).fits k e (route (x.1 0)) (route (x.1 i.succ)):=by
 constructor
 · change At (mark β (readAt x i.succ)) (mark β (readAt x 0)) e a at w
   have bit : ∀ c : Fin 2,c=0∨c=1:=by decide
   cases a with
   | idle =>
     cases z with
     | none=>trivial
     | some y=>exact ok y rfl
   | hold | leave =>
     change here k _ _=here k _ _
     rw [now_read β,now_read β]
     exact w.1
   | enter | raw | sign =>
     have u:=w.1
     simp only [Stamp.siteOK,Act.record,gateSite,now_read β,bit_read β]
     rcases bit ((mark β (readAt x 0)).path e) with a|a <;>
       simp [Prices.joiner,Prices.side,a] at u ⊢ <;> exact u
 · by_cases z' : a=.idle
   · subst a
     trivial
   have v:=w.facts.2.2.2.2.2.2 z'
   simp only [Stamp.bitOK,Act.record,if_neg z',bitAt,bit_read β]
   exact tracks.bit v
end A156.Episodes
end
section
noncomputable section
namespace A156.Episodes
open A156.Partition A156.Tail A156.C4 A156.Accepted A156.Sampling A156.Three A156.Prices A156.Calendar
structure Invoice (p : Position) (k q : Nat) where
 roles : Schedule q
 pin : Fin q→ Nat→ ExtraSite p
 base : Fin q→ Cursor p k 0
 focus : TargetSheet p k
 endTime : focus.clock≤k+44
 guard : Group (Entry p) (q+1)→ GroupRoot (q+1)→ Prop
 guardFee : Rat
namespace Invoice
variable {p : Position} {k q : Nat} (z : Invoice p k q)
def cmd (i : Fin q) (e : Nat):=(z.roles.role i e).record k e (z.pin i e)
def stream (i : Fin q):=(replay (z.base i) (z.cmd i) 38).sheet
def routesOK (v : Group (Entry p) (q+1)):=z.focus.test () (route (v 0)) ∧
 ∀ i : Fin q,(z.stream i).test (route (v 0)) (route (v i.succ))
def valid:=0≤z.guardFee ∧
 ∀ v,z.routesOK v→ (roots.iid (q+1)).prob (z.guard v) ≤ z.guardFee
def routeFee:=cost k z.focus.mask * times q (fun i ↦ cost k (z.stream i).mask)
def timeFee:=dyadic z.focus.paid * times q (fun i ↦
 dyadic (charge k (Stamp.costOf (z.base i).sheet) (z.cmd i) 38).paid)
theorem route_time : z.routeFee=z.timeFee:=by
 unfold routeFee timeFee stream
 rw [Sheet.cost_at _ z.endTime]
 apply congrArg (fun a ↦ dyadic z.focus.paid*times q a)
 exact funext (fun i ↦ replay_price ..)
theorem routes_pay (shape : owners p=2^k) :
   ((entries p).iid (q+1)).prob z.routesOK ≤ z.timeFee:=by
 rw [← route_time]
 let P:=fun t : Entry p ↦ z.focus.test () (route t)
 let Q := fun (t : Entry p) (w : Group (Entry p) q) ↦
   ∀ i,(z.stream i).test (route t) (route (w i))
 have c:=conditioned (entries p) ((entries p).iid q) P Q
   (fun t _ ↦ joint_price k shape q _ _ (fun i ↦ (z.stream i).force (route t)))
 have e : ((entries p).iid (q+1)).prob z.routesOK =
     (A156.Tail.joint (entries p) ((entries p).iid q)).prob
       (fun a ↦ P a.1∧Q a.1 a.2):=by
   simp only [routesOK,P,Q,Mean.prob,A156.Tail.joint,Mean.iid,Mean.bind,Mean.point,
     Fin.cases_zero,Fin.cases_succ]
 rw [e]
 exact Rat.le_trans c (Rat.mul_le_mul_of_nonneg_right
   (fixed_price k shape _ _ (z.focus.force ()))
   (times_positive q _ (fun _ ↦ nonneg_cost _ _)))
variable (β : Books)
def event (x : Layout p (q+1)) :=
 z.routesOK x.1∧z.guard x.1 x.2.1 ∧
 (∀ j,z.roles.ordinary β j (x.2.2.1 j))∧z.roles.terminal β x.2.2.2
def fee:=z.timeFee * (z.guardFee * z.roles.product β)
theorem event_pay (shape : owners p=2^k) (ok : z.valid) :
   (layouts p (q+1)).prob (z.event β) ≤ z.fee β := by
 have pos:=z.roles.product_nonnegative β
 let Y := A156.Tail.joint (roots.iid (q+1))
   (A156.Tail.joint ((c52.iid (q+1)).iid 12) (words.iid (q+1)))
 let Q := fun (v : Group (Entry p) (q+1))
     (b : GroupRoot (q+1) × (Fin 12→ GroupWord (q+1)) × GroupEnd (q+1)) ↦
   z.guard v b.1∧(∀ j,z.roles.ordinary β j (b.2.1 j))∧z.roles.terminal β b.2.2
 have upper (v) (hv : z.routesOK v) : Y.prob (Q v) ≤ z.guardFee * z.roles.product β := by
   have w:=joint_all (roots.iid (q+1)) ((c52.iid (q+1)).iid 12) (words.iid (q+1))
     (z.guard v) (fun a ↦ ∀ j,z.roles.ordinary β j (a j)) (z.roles.terminal β)
   rw [independent_rows] at w
   have w' : Y.prob (Q v)=(roots.iid (q+1)).prob (z.guard v)*z.roles.product β := w
   rw [w']
   exact Rat.mul_le_mul_of_nonneg_right (ok.2 v hv) pos
 exact Rat.le_trans (conditioned ((entries p).iid (q+1)) Y z.routesOK Q upper)
   (Rat.mul_le_mul_of_nonneg_right (z.routes_pay shape) (Rat.mul_nonneg ok.1 pos))
end Invoice
end A156.Episodes
end
end
section
namespace A156.Episodes.Schedule
open A156.Accepted A156.Three
variable {q : Nat} (s : Schedule q)
def crop : Schedule q where
 role:=fun i e ↦ if e<38 then s.role i e else .idle
 miss:=fun e ↦ if e<38 then s.miss e else false
theorem crop_role (i : Fin q) {e} (he : e<38) : s.crop.role i e=s.role i e:=by simp [crop,he]
theorem crop_priced {e} (he : e<38) (x : Nat) (a : Fin q→Nat) :
    s.crop.priced e x a ↔ s.priced e x a:=by simp only [priced,supported,crop,if_pos he]
theorem crop_final (x : Nat) (a : Fin q→Nat) :
  s.crop.finalOK x a ↔ s.finalOK x a:=by simp [crop,finalOK]
theorem crop_trip (β : Books) (j : Fin 12) (w : GroupWord (q+1)) :
  s.crop.ordinary β j w ↔ s.ordinary β j w:=by
 exact forall_congr' (fun d ↦ s.crop_priced (by omega) _ _)
theorem crop_end (β : Books) (w : GroupEnd (q+1)) :
   s.crop.terminal β w ↔ s.terminal β w:=by
 exact and_congr (forall_congr' (fun d ↦ s.crop_priced (by omega) _ _))
   (forall_congr' (fun _ ↦ s.crop_final _ _))
end A156.Episodes.Schedule
end
section
namespace A156.Episodes.Pair17
open A156.C4
def up : List Nat:=[0x15dd2ce5ef2bd2dcc4042bffaf104ffd3f65626e5955cce,0x193d6ac8858a6eb40fe349917271ad08527f343aa140dff,0x4f24505f42c66ecb43a4ed83c3249ee535c37f21ff6b1,0x13557f98cb536a96cbf1a903d1ffd4f49d8a1727319ab9be,0x174aeb1c3d45fe7ae51e6aa094e902c33e0eaa7f34dd76d,0,0,0x11411c86eb0f04a8c8bc29ed3e543dff835e0,0x7ce8d4b9413847046042ee804ac935dde5c2fe7091b,0x1ef7e93b9f86f1954a75154d7257271a87dab91f9a3b7,0x2e3b60b95efa53715033aa2ddcac81242ba3d36053b6f4]
def down : List Nat:=[0x15dd2ce5eca53dcaada756cb2dc9ab2257b9f5718eeb7c4,0x193d6ac88559f6fa102fc9b876240661741a616430e6b42,0x4f24505f3cfdbcb00adc63d9bf7f23627160601679c2f,0x13557f98cb4d1d555ec3594174c6e72c4daaa413bbba3585,0x174aeb1c3d3b0d987a3d90ff3e1955ff4bec713bbe0d6c7,0,0,0x11411c86eb0a15ab8c2fe90792a86f3cf544b,0x7ce8d4b94114ca9edf18ab878090eec57c8ae43e9c6,0x1ef7e93b9f44bd689c6533d244e1714bb56daad661461,0x2e3b60b95ead991296a55d26e433c9c5ffcd0bb68c0d89]
def upper : Nat:=0x17f0fcb856ccf5e64bba1345c1cb199de0e28c90a8de8c4f
def lower : Nat:=0x17f0fcb85699db5efb7e5c6329fd0c7f2f6e6cd0db052b7c
theorem pinned : selectedCols=[4,5,12,19,22,27,28,29,30,31,32]∧(colsTable .u16).getD 15 []=up ∧
  (rowSums .u16).getD 15 0=upper:=by decide +kernel
theorem directed : up.sum=upper∧down.sum=lower∧(up.zip down).all (fun z ↦ decide (z.2≤z.1)) ∧
  (upper-lower)*10^12 < 2*upper:=by decide +kernel
theorem price : rowUpper .u16 17=(upper:Rat) / ((2^300 : Nat):Rat):=by
 unfold rowUpper
 rw [show 17-2=15 by decide,pinned.2.2]
end A156.Episodes.Pair17
end
section
namespace A156.Cone
open A156.Partition A156.Three A156.Prices A156.Episodes A156.Chronology A156.Geometry
variable {q : Nat} {H : Tape q} {t : Mark} {S : Pool q}
def Pins (H : Tape q) (t : Mark) (s x : Nat) := ∃ e,Hole H t e∧s=e+1 ∧
 (x=left (sib t e)∨x=right (sib t e))
theorem normal (c : Assigned H t 19) {e} (h : Hole H t e) :
    1≤37-e∧Repair H t e 1:=by
  have he:=hole_bound H t c.2.1 h
  exact ⟨by omega,(fast_data H t c.2.2 rfl).2.2 e h⟩
theorem Basis.fast_sites (m : Basis H t S) (c : Assigned H t 19) {e} (h : Hole H t e) :
    occupied H S (e+1) (left (sib t e))∧occupied H S (e+1) (right (sib t e)):=by
  obtain ⟨l,p⟩:=normal c h
  have a:=(m.preserves h l).mp p
  simpa only [tree,or_false] using a
theorem fast_complete (c : Assigned H t 19)
   (has : ∀ e,Hole H t e→ occupied H S (e+1) (left (sib t e)) ∧
     occupied H S (e+1) (right (sib t e))) : Complete H t S:=by
 intro z r
 rcases r with ⟨e,n,h,_,b,rfl⟩|⟨d,_,hd,b,_,rfl⟩
 · apply (service ..).mpr
   right
   cases n with
   | zero =>
     rcases b with a|a
     · have:=(normal c h).1
       omega
     · exact False.elim ((hole_tree h).mp a)
   | succ n =>
     exact ⟨Or.inl (has e h).1,Or.inl (has e h).2⟩
 · exact False.elim (b ((fast_data H t c.2.2 rfl).1 d hd))
theorem Basis.fast_exact (m : Basis H t S) (c : Assigned H t 19) (s x : Nat) :
   occupied H S s x ↔ Pins H t s x:=by
 constructor
 · rintro ⟨i,u,rfl⟩
   obtain ⟨z,b,r,_,no⟩:=m.essential (i,s) u
   apply Classical.byContradiction
   intro miss
   have keep : ∀ e y,Pins H t e y→ occupied H S e y→ occupied H (remove S (i,s)) e y:=by
     rintro e y a ⟨j,h,rfl⟩
     refine ⟨j,⟨h,?_⟩,rfl⟩
     intro eq
     obtain ⟨rfl,rfl⟩:=Prod.mk.inj eq
     exact miss a
   exact no (fast_complete c (S:=remove S (i,s)) (fun e g ↦
     ⟨keep _ _ ⟨e,g,rfl,.inl rfl⟩ (m.fast_sites c g).1,
      keep _ _ ⟨e,g,rfl,.inr rfl⟩ (m.fast_sites c g).2⟩) z r b)
 · rintro ⟨e,h,rfl,a|a⟩
   · exact a.symm ▸ (m.fast_sites c h).1
   · exact a.symm ▸ (m.fast_sites c h).2
end A156.Cone
end
section
namespace A156.Cone
open A156.Partition A156.Three A156.Prices A156.Episodes A156.Chronology A156.Geometry
open A156.Calendar A156.Two
variable {q : Nat} {H : Tape q} {t : Mark} {S : Pool q} {e : Nat}
theorem Basis.oriented (m : Basis H t S) (c : Assigned H t 19) (h : Hole H t e) :
   ∃ i j,i ≠ j∧(∀ n,S (n,e+1) ↔ n=i∨n=j) ∧
     (H i).site (e+1)=aim t e true true∧(H j).site (e+1)=aim t e true false:=by
 obtain ⟨⟨i,si,a⟩,⟨j,sj,b⟩⟩:=m.fast_sites c h
 have ne : i≠j:=by rintro rfl;exact distinct _ (a.symm.trans b)
 have all : ∀ n,S (n,e+1) ↔ n=i∨n=j:=by
   intro n
   constructor
   · intro sn
     obtain ⟨f,_,d,u⟩:=(m.fast_exact c _ _).mp ⟨n,sn,rfl⟩
     have y : f=e:=by omega
     subst f
     exact u.imp (fun s ↦ m.no_double sn si (s.trans a.symm))
       (fun s ↦ m.no_double sn sj (s.trans b.symm))
   · rintro (rfl|rfl) <;> assumption
 cases bit : (t.path e).val==0 with
 | false=>exact ⟨j,i,Ne.symm ne,fun n ↦ (all n).trans or_comm,
     by simp [aim,bit]; exact b,by simp [aim,bit]; exact a⟩
 | true=>exact ⟨i,j,ne,all,by simp [aim,bit];exact a,by simp [aim,bit];exact b⟩
theorem outside (a t : Mark) (e : Nat) (p : rel t a e=1025∨rel t a e=1028) :
  observe a t e=.idle:=by
 obtain ⟨f,g,w⟩:=pressed_off _ p
 exact roles_unique (at_observe ..)
  (show At _ _ _ .idle from ⟨f,fun v ↦ by rw [isolated] at v;grind⟩)
theorem shared {a t : Mark} {e : Nat}
    (n : a.site e=(if previous t e=0 then right (t.site e) else left (t.site e))) :
    ¬live a t e∧(observe a t e≠.idle→
      (observe a t e=.enter ↔ (t.path e).val≠previous t e)):=by
  obtain ⟨r,z,d⟩:=near_role a t e n
  refine ⟨(Role.properties z).2.1,?_⟩
  have l:=at_observe a t e
  have sep:=exclusive a t e
  have f:=(Role.properties z).2.1
  generalize observe a t e=w at *
  cases w <;> cases r <;> simp [Role.fits,Role.change,At] at l z d ⊢ <;> grind
end A156.Cone
end
section
namespace A156.Episodes
open A156.Partition A156.Prices A156.Three A156.Two A156.Chronology A156.Geometry
open A156.Accepted A156.Sampling A156.Tail A156.Calendar A156.Cone
variable {p : Position} {q : Nat}
section Reader
variable (β : Books) (x : Layout p (q+1)) (k e : Nat)
theorem before_read (i : Fin (q+1)) :
  prior k (route (x.1 i)) e=previous (mark β (readAt x i)) e:=by
 cases e with
 | zero =>
  simp only [prior,previous,Nat.add_zero,route_serial,at_root]
  change (64*_ + leaf (tape (route (x.1 i))))%2=leaf (tape (route (x.1 i)))%2
  omega
 | succ j =>
  simp only [prior,previous,←Nat.add_assoc]
  exact bit_read β x k j i
theorem directive_fits {g : Guide} (h : g.actual (mark β (target x)) e) :
    g.fits k e (route (x.1 0)):=by
  cases g with
  | any=>trivial
  | fixed b=>rw [Guide.fits,bit_read β]; exact h
  | change d =>
    rw [Guide.fits,bit_read β,before_read β]
    have b:=previous_lt (mark β (readAt x 0)) e
    unfold Guide.actual target at h
    cases d <;> simp at h ⊢ <;> omega
end Reader
variable {k : Nat}
structure Compass (p : Position) (k n : Nat) where
 sheet : TargetSheet p k
 ready : sheet.clock≤k+6+n
def Compass.empty : Compass p k 0:=⟨Sheet.blank,Nat.zero_le _⟩
def steer {e : Nat} (c : Compass p k e) (g : Guide) : Compass p k (e+1) :=
  ⟨instruct c.sheet e c.ready g,(instruct_spec c.sheet e c.ready g).1⟩
variable (c : Compass p k 0) (u : Nat→ Guide)
def aimAt : (n : Nat)→ Compass p k n
 | 0=>c
 | e+1=>steer (aimAt e) (u e)
def guideCost : Nat→ Nat
 | 0=>0
 | e+1=>guideCost e+(u e).power
theorem guide_test (n : Nat) (t : Pair p) :
  (aimAt c u n).sheet.test () t ↔ c.sheet.test () t ∧ ∀ e<n,(u e).fits k e t:=by
 induction n with
 | zero=>simp [aimAt]
 | succ e ih =>
  rw [aimAt,steer]
  change (instruct ..).test () t ↔ _
  rw [(instruct_spec ..).2.2,ih,Nat.forall_lt_succ_right,and_assoc]
theorem guide_paid (n : Nat) : (aimAt c u n).sheet.paid=c.sheet.paid+guideCost u n:=by
 induction n with
 | zero=>rfl
 | succ e ih =>
  rw [aimAt,steer]
  change (instruct ..).paid=_
  rw [(instruct_spec ..).2.1,ih,guideCost,Nat.add_assoc]
namespace Invoice
variable (z : Invoice p k q)
open scoped Classical
def overlaps (e : Nat) (i : Fin q):=z.pin i e≠none∧z.roles.role i e≠.idle
noncomputable def direct (e : Nat) : Guide :=
 if h : ∃ i,z.overlaps e i then .change (decide (z.roles.role (Classical.choose h) e=.enter)) else .any
end Invoice
end A156.Episodes
end
section
noncomputable section
namespace A156.Episodes
open A156.Partition A156.Prices A156.Three A156.Two A156.Chronology A156.Geometry
open A156.Accepted A156.Sampling A156.Tail A156.Calendar A156.Cone
open scoped Classical
structure Prefix (p : Position) (k q : Nat) where
 target : Compass p k 0
 name : Fin q→ Cursor p k 0
 guard : Group (Entry p) (q+1)→ GroupRoot (q+1)→ Prop
 rootPrice : Rat
variable {p : Position} {k q : Nat} {c : Nat}
namespace Prefix
variable (s : Prefix p k q)
def start (v : Group (Entry p) (q+1)):=s.target.sheet.test () (route (v 0)) ∧
 ∀ i : Fin q,(s.name i).sheet.test (route (v 0)) (route (v i.succ))
def holds (x : Layout p (q+1)):=s.start x.1∧s.guard x.1 x.2.1
def valid:=0≤s.rootPrice ∧ ∀ v,s.start v→ (roots.iid (q+1)).prob (s.guard v) ≤ s.rootPrice
def ignore : Prefix p k q:=⟨Compass.empty,fun _ ↦ Cursor.empty,fun _ _ ↦ True,1⟩
theorem ignore_holds (x : Layout p (q+1)) : (ignore (k:=k)).holds x :=
 ⟨⟨trivial,fun _ ↦ trivial⟩,trivial⟩
theorem ignore_ok : (ignore (p:=p) (k:=k) (q:=q)).valid:=by
 refine ⟨by change (0:Rat)≤1;decide,?_⟩
 intro _ _
 change (roots.iid (q+1)).prob (fun _ ↦ True)≤1
 simp only [Mean.prob,ind,if_true,Mean.const,Rat.le_refl]
variable (β : Books) (x : Layout p (q+1)) (S : Pool q)
end Prefix
end A156.Episodes
end
end
section
noncomputable section
namespace A156.Episodes
open A156.Partition A156.Prices A156.Three A156.C4 A156.Accepted A156.Sampling A156.Tail A156.Cone
open scoped Classical
variable {p : Position} {k q c : Nat}
def rectangle (p : Position) (n : Nat) : List (Layout p n) :=
 (List.finRange ((total p)^n)).map fun z ↦ unassign p (digit (positive p) z)
theorem rectangle_complete {n : Nat} (x : Layout p n) : x ∈ rectangle p n:=by
  refine List.mem_map.mpr ⟨rank n (assign x),List.mem_finRange _,?_⟩
  rw [digits_rank]
  exact unassign_assign x
def trial (β : Books) (c : Nat) (x : Layout p (q+1)) :=
 let H:=marks β (rest x)
 let t:=mark β (target x)
 Extra H t∧Assigned H t c
structure Policy (p : Position) (k q : Nat) (β : Books) (c : Nat) where
 seed : Layout p (q+1)→ Prefix p k q
 safe : ∀ x,trial β c x→ (seed x).valid∧(seed x).holds x
namespace Policy
variable {β : Books} (d : Policy p k q β c)
def free : Policy p k q β c where
 seed:=fun _ ↦ Prefix.ignore
 safe:=fun x _ ↦ ⟨Prefix.ignore_ok,Prefix.ignore_holds x⟩
def chosen (x : Layout p (q+1)) (h : trial β c x) : Pool q :=
 Classical.choose (basis_exists _ _ h.1.1)
theorem chosen_ok (x : Layout p (q+1)) (h : trial β c x) :
  Basis (marks β (rest x)) (mark β (target x)) (chosen x h) :=
 Classical.choose_spec (basis_exists _ _ h.1.1)
end Policy
end A156.Episodes
end
end
section
noncomputable section
namespace A156.Episodes.Row17
open A156.Partition A156.Prices A156.Three A156.C4 A156.Accepted A156.Sampling A156.Tail A156.Cone A156.U16Q17
abbrev books : Books:=pinned A156.Close.books
abbrev Strategies (p : Position) := ∀ c : Nat,Policy p 4 17 books c
variable (p : Position) (hu : stratum p=.u16) (y : Target) (s : Strategies p)
include hu
end A156.Episodes.Row17
end
end
section
noncomputable section
namespace A156.Episodes.Strata
open A156.Partition A156.Three A156.Accepted A156.Sampling A156.Tail A156.C4
variable {p r : Position} (h : stratum p=stratum r)
include h in
theorem owner_eq : owners p=owners r:=by
 rw [(shape_slot p).2,(shape_slot r).2,h]
theorem width_eq (p : Position) :
  copies p=match stratum p with | .u16=>25 | .u32=>15 | .u64=>9:=by
 unfold copies residual stratum
 by_cases a : p.f1.val<960 <;> by_cases b : p.f3.val<312 <;> simp [a,b]
include h in
theorem multiplicity : count p=count r:=by
 rw [count,count,width_eq p,width_eq r,h]
abbrev Atom (p : Position):=Local p × Fin (count p)
def translate (x : Atom p) : Atom r :=
 ((Fin.cast (owner_eq h) x.1.1,x.1.2),Fin.cast (multiplicity h) x.2)
theorem undo (x : Atom p) : translate h.symm (translate h x)=x:=by
 unfold translate
 simp only [Fin.cast_cast]
 rfl
def code (i : Fin (total p)) : Fin (total r) :=
 (allIndices r).write (translate h ((allIndices p).read i))
theorem undo_code (i : Fin (total p)) : code h.symm (code h i)=i:=by
 rw [code,code,Enumeration.read_write,undo,Enumeration.write_read]
theorem same_mark (β : Books) (x : Atom p) :
   mark β (atPos r (translate h x).1)=mark β (atPos p x.1):=by
 have move (i : Nat) : walk (atPos r (translate h x).1) i=walk (atPos p x.1) i:=by
   induction i with
   | zero=>rfl
   | succ i ih=>rw [walk,walk,ih];rfl
 have ext (m n : Mark) (e₁ : m.owner=n.owner) (e₂ : m.leaf=n.leaf)
     (e₃ : m.site=n.site) (e₄ : m.path=n.path) (e₅ : m.rootRank=n.rootRank)
     (e₆ : m.rank=n.rank) (e₇ : m.bottom=n.bottom) : m=n:=by
   cases m
   cases n
   simp_all only
 exact ext _ _ rfl rfl (funext (fun i ↦ congrArg (· %2053) (move (6+i)))) rfl rfl rfl rfl
theorem read_position (y : Target) (p : Position) (j : Fin (total p)) :
  readDraw (visit y p j)=atPos p ((allIndices p).read j).1 :=
 read_nth y (atPos p ((allIndices p).read j).1) ((allIndices p).read j).2
theorem mark_visit (β : Books) (y z : Target) (i : Fin (total p)) :
  mark β (readDraw (visit z r (code h i)))=mark β (readDraw (visit y p i)):=by
 rw [read_position,read_position,code,Enumeration.read_write,same_mark]
include h in
theorem same_law (β : Books) (y z : Target) : law β y p=law β z r:=by
 have perm (f : Mark→ Rat) : (law β y p).run f=(law β z r).run f:=by
  let g:=fun j ↦ f (mark (pinned β) (readDraw (visit z r j)))
  have inj : ∀ i j,code h i=code h j→ i=j:=by
   intro i j e
   have u:=congrArg (code h.symm) e
   rwa [undo_code,undo_code] at u
  have onto : ∀ i,∃ j,code h j=i:=fun i ↦ ⟨code h.symm i,undo_code h.symm i⟩
  have eq:=flat_reindex (fin_flat (positive p)) (fin_flat (positive r))
   (fin_exchange (positive r)) (code h) inj onto g
  unfold g at eq
  simp only [mark_visit h (pinned β) y z] at eq
  exact eq
 have e:=funext perm
 generalize law β y p=a at e ⊢
 generalize law β z r=b at e ⊢
 cases a;cases b;simp_all only
end A156.Episodes.Strata
end
end
section
noncomputable section
namespace A156.G2.ClipBridge.Pop
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open Candidate.Scheme.A156.ClipMean Candidate.Scheme.A156.ClipMargin
open Candidate.Scheme.A156.ClipTail
def rep : Owner→ Position
 | .u16=>⟨0,0,0,0⟩
 | .u32=>⟨0,0,0,312⟩
 | .u64=>⟨0,960,0,312⟩
theorem rep_class (g : Owner) : stratum (rep g)=g:=by
 cases g <;> rfl
def canonical (g : Owner):=law frozenBooks baseTarget (rep g)
theorem transport (p : Position) (y : Target) :
  law frozenBooks y p=canonical (stratum p) :=
 A156.Episodes.Strata.same_law (rep_class (stratum p)).symm frozenBooks y baseTarget
theorem margin_transport (f : Rat→ Rat→ Rat→ Rat) (p : Position) (q : Nat) :
  marginPart f p q=marginPart f (rep (stratum p)) q:=by
 unfold marginPart
 rw [transport p baseTarget,← factor_eq p,← factor_eq (rep (stratum p)),rep_class]
 rfl
def localMean (g : Owner):=direct (canonical g)
def localPrice (g : Owner) (q : Nat) :=
 marginPart small (rep g) q + marginPart large (rep g) q
def exactMean : Cost:=fun y g ↦ factor g * row (mass y g) (localMean g)
def exactMargin : Cost:=fun y g ↦ row (mass y g) (localPrice g)
def exactTail : Cost:=fun y g ↦ factor g * tail (mass y g) (localMean g) B1.N
theorem exact_mean (E : List Position) : meanTable E=charge exactMean E:=by
 unfold meanTable charge
 apply congrArg (sumFinQ E.length)
 funext i
 unfold exactMean
 rw [factor_eq,transport]
 rfl
theorem exact_margin (E : List Position) : marginTable E=charge exactMargin E:=by
 unfold marginTable charge
 apply congrArg (sumFinQ E.length)
 funext i
 unfold exactMargin
 simp only [margin_transport small E[i],margin_transport large E[i]]
 rfl
theorem exact_tail (E : List Position) : tailTable E=charge exactTail E:=by
 unfold tailTable charge
 apply congrArg (sumFinQ E.length)
 funext i
 unfold exactTail
 rw [factor_eq,transport]
 rfl
theorem mean_twelve :
  (∀ (y : Target) (E : List Position),E.Nodup→ B1.Y1 ≤ retained E→
   meanCharge y E ≤ Frozen.capMean) ↔ Twelve exactMean (Frozen.capMean):=by
 rw [capMean_iff,finite_exact]
 simp only [Lists,exact_mean]
theorem margin_twelve :
  (∀ (y : Target) (E : List Position),E.Nodup→ B1.Y1 ≤ retained E→
   marginCharge y E ≤ 3543691525 / 2^34) ↔ Twelve exactMargin (3543691525 / 2^34):=by
 rw [margin_iff,finite_exact]
 simp only [Lists,exact_margin]
theorem tail_twelve :
  (∀ (y : Target) (E : List Position),E.Nodup→ B1.Y1 ≤ retained E→
   highCharge y E ≤ Frozen.loss) ↔ Twelve exactTail (Frozen.loss):=by
 rw [high_iff,finite_exact]
 simp only [Lists,exact_tail]
def Exact (test : Cost→ Rat→ Prop) :=
 test exactMean Frozen.capMean∧test exactMargin marginLimit∧test exactTail Frozen.loss
end A156.G2.ClipBridge.Pop
end
end
section
noncomputable section
namespace A156.G2.ClipBridge.Pop
open A156.G2.Thinning A156.G2.Consumer
open A156.C4 (Owner)
open Candidate.Scheme.A156.ClipMass
theorem cross_step {s t w a b c d : Rat}
    (hw : 0 ≤ w) (ht : w ≤ t) (hs : t ≤ s) (ac : a ≤ c) (bd : b ≤ d) (cd : c ≤ d) :
    t * ((s-w)*a + w*b) ≤ s * ((t-w)*c + w*d):=by
  have a1:=Rat.mul_le_mul_of_nonneg_left ac
    (Rat.mul_nonneg (show 0 ≤ t by grind) (show 0 ≤ s-w by grind))
  have a2:=Rat.mul_le_mul_of_nonneg_left bd (Rat.mul_nonneg (show 0 ≤ t by grind) hw)
  have a3:=Rat.mul_le_mul_of_nonneg_left cd
    (Rat.mul_nonneg hw (show 0 ≤ s-t by grind))
  grind
theorem cast_diff {s w : Nat} (hw : w ≤ s) :
    ((s-w : Nat) : Rat)=(s : Rat) - (w : Rat):=by
  have eq : ((s-w : Nat) : Rat) + (w : Rat)=(s : Rat):=by
    rw [← Rat.natCast_add,Nat.sub_add_cancel hw]
  grind
theorem cross {s t w : Nat} (hw : w ≤ t) (ht : t ≤ s) (n : Nat)
    {f : Nat→ Rat} (rise : RisingQ f) :
    (t : Rat)^n * VisitsQ (s-w) w n f ≤ (s : Rat)^n * VisitsQ (t-w) w n f:=by
  induction n generalizing f with
  | zero=>rw [Rat.pow_zero,Rat.pow_zero,VisitsQ,VisitsQ]; exact Rat.le_refl
  | succ n ih =>
    have dom : VisitsQ (t-w) w n f ≤ VisitsQ (t-w) w n (shiftQ f):=visitsQ_mono _ _ _ rise
    have h:=cross_step Rat.natCast_nonneg (Rat.natCast_le_natCast.mpr hw)
      (Rat.natCast_le_natCast.mpr ht) (ih rise) (ih (shiftQ_rising rise))
      (Rat.mul_le_mul_of_nonneg_left dom (C4.rat_pow_nonneg Rat.natCast_nonneg n))
    rw [Rat.pow_succ,Rat.pow_succ,VisitsQ,VisitsQ,cast_diff (Nat.le_trans hw ht),
      cast_diff hw]
    grind
def average (s w n : Nat) (f : Nat→ Rat) :=
 VisitsQ (s-w) w n f / (s : Rat)^n
theorem average_le {s t w : Nat} (pos : 0 < t) (hw : w ≤ t) (ht : t ≤ s)
    (n : Nat) {f : Nat→ Rat} (rise : RisingQ f) :
    average s w n f ≤ average t w n f:=by
  have ps:=C4.rat_pow_pos (Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le pos ht)) n
  have pt:=C4.rat_pow_pos (Rat.natCast_pos.mpr pos) n
  have h:=cross hw ht n rise
  unfold average
  apply rat_div_le_of_le_mul ps
  apply Rat.le_of_mul_le_mul_left _ pt
  have mul (v : Rat) : (t : Rat)^n * (v / (t : Rat)^n)=v:=by
    rw [Rat.div_def,Rat.mul_comm v,← Rat.mul_assoc,
      Rat.mul_inv_cancel _ (Rat.ne_of_gt pt),Rat.one_mul]
  rw [← Rat.mul_assoc,mul,Rat.mul_comm _ ((s : Rat)^n)]
  exact h
theorem average_nn {s w : Nat} (ps : 0 < s) (n : Nat) {f : Nat→ Rat} (h : NonnegQ f) :
    0 ≤ average s w n f:=by
  have pow:=C4.rat_pow_pos (Rat.natCast_pos.mpr ps) n
  rw [average,Rat.div_def]
  exact Rat.mul_nonneg (visitsQ_nonneg _ _ _ h) (Rat.le_of_lt (Rat.inv_pos.mpr pow))
theorem slot_small (g : Owner) : g.slot ≤ B1.Y1:=by cases g <;> decide +kernel
theorem y1_pos : 0 < B1.Y1:=by decide +kernel
theorem grid_eq (s : Nat) (hs : B1.Y1 ≤ s) (g : Owner) (f : Nat→ Rat) :
  average s g.slot B1.N f =
   total (fun q ↦ mass s g q * f q) (B1.N+1):=by
 rw [average,visitsQ_div_eq_sumRange_binomPMF _ _ _ (Nat.lt_of_lt_of_le y1_pos hs)
  (Nat.le_trans (slot_small g) hs),range_eq_total]
 rfl
theorem mass_total (s : Nat) (hs : B1.Y1 ≤ s) (g : Owner) :
  total (mass s g) (B1.N+1)=1:=by
 have eq:=grid_eq s hs g (fun _ ↦ 1)
 have pow:=C4.rat_pow_pos (Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le y1_pos hs)) B1.N
 simp only [Rat.mul_one,average,visitsQ_const,Rat.one_mul,
  Nat.sub_add_cancel (Nat.le_trans (slot_small g) hs)] at eq
 rw [← eq,Rat.div_def,Rat.mul_inv_cancel _ (Rat.ne_of_gt pow)]
def RisingPrice (w : Cost) :=
 ∀ g,∃ (c : Rat) (f : Nat→ Rat),0 ≤ c∧NonnegQ f∧RisingQ f ∧
  ∀ s,B1.Y1 ≤ s→ w s g=c * average s g.slot B1.N f
theorem dominant {w : Cost} (h : RisingPrice w) (s : Nat) (hs : B1.Y1 ≤ s)
    (g : Owner) : 0 ≤ w s g∧w s g ≤ w B1.Y1 g:=by
  obtain ⟨c,f,pos,nn,rise,eq⟩:=h g
  rw [eq s hs,eq B1.Y1 (Nat.le_refl _)]
  exact ⟨Rat.mul_nonneg pos (average_nn (Nat.lt_of_lt_of_le y1_pos hs) _ nn),
    Rat.mul_le_mul_of_nonneg_left (average_le y1_pos (slot_small g) hs _ rise) pos⟩
def Grid (w : Cost) (cap : Rat):=full (w B1.Y1) ≤ cap
theorem of_grid {w : Cost} {cap : Rat} (h : RisingPrice w) (top : Grid w cap) :
    Budget w cap:=by
  refine one_line (w B1.Y1) (fun _ ↦ 0) 0 ?_ ?_ ?_
  · constructor
    · intro g
      simpa only [line,Rat.mul_zero,Rat.add_zero] using (dominant h _ (Nat.le_refl _) g).1
    · simpa only [full,bill,line,Rat.mul_zero,Rat.add_zero,Grid] using top
  · constructor
    · intro g
      simpa only [line,Rat.mul_zero,Rat.add_zero] using (dominant h _ (Nat.le_refl _) g).1
    · simpa only [full,bill,line,Rat.mul_zero,Rat.add_zero,Grid] using top
  · intro d hd g
    have h1 : B1.Y1 ≤ B1.Y0:=by decide
    have h2 : B1.Y1 ≤ B1.Y0-d:=by unfold limit at hd; omega
    simpa only [line,Rat.mul_zero,Rat.add_zero] using (dominant h _ h2 g).2
end A156.G2.ClipBridge.Pop
end
end
section
noncomputable section
namespace A156.G2.ClipBridge.Pop
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open Candidate.Scheme.A156.ClipMass Candidate.Scheme.A156.ClipMean
open Candidate.Scheme.A156.ClipMargin Candidate.Scheme.A156.ClipTail
theorem factor_nn (g : Owner) : 0 ≤ factor g:=by
 have h:=a150Weight_nonneg (rep g)
 rwa [← factor_eq,rep_class] at h
theorem rising_mean : RisingPrice exactMean:=by
 intro g
 let a:=canonical g
 refine ⟨factor g,directCapMean 28 a,factor_nn g,directCapMean_nonneg 28 a,
   directCapMean_rising 28 a,?_⟩
 intro s hs
 rw [exactMean, grid_eq s hs, compress _ _ (by decide) (mass_total s hs g)
   (directCapMean_zero 28 a) (fun _ h ↦ directCapMean_plateau 28 a h)]
 unfold row a canonical localMean
 rw [cap_agrees (Nat.le_refl 28)]
 apply congrArg (factor g * ·)
 apply congrArg (· + _)
 unfold spanSum
 apply agree
 intro i hi
 dsimp only
 rw [cap_agrees (by omega : 1+i ≤ 28)]
 rfl
theorem rising_margin : RisingPrice exactMargin:=by
 intro g
 let a:=canonical g
 let f:=ellDirectCapMean 28 Frozen.margin (a150Weight (rep g)) a
 refine ⟨1, f, by decide, ellDirectCapMean_nonneg 28 frozen_margin_pos _ a,
   ellDirectCapMean_rising 28 frozen_margin_pos (a150Weight_nonneg (rep g)) a,?_⟩
 intro s hs
 rw [Rat.one_mul,grid_eq s hs]
 exact (compress_mean (mass s g) f (marginPart small (rep g)) (marginPart large (rep g))
   (mass_total s hs g) (ellDirectCapMean_zero 28 frozen_margin_pos _ a)
   (fun _ h ↦ ellDirectCapMean_plateau 28 _ _ a h) (fun q _ h ↦ margin_split (rep g) q h)).symm
def excessAt (g : Owner) (q : Nat) :=
 direct (canonical g) q - directCapMean 28 (canonical g) q
theorem excess_zero (g : Owner) {q : Nat} (h : q ≤ 28) : excessAt g q=0:=by
  rw [excessAt,canonical,cap_agrees h,Rat.sub_self]
theorem excess_rising (g : Owner) : RisingQ (excessAt g):=by
 intro q
 by_cases h : q < 28
 · rw [excess_zero g (Nat.le_of_lt h), excess_zero g (show q+1 ≤ 28 by omega)]
   exact Rat.le_refl
 · have step:=direct_rising (canonical g) q
   rw [excessAt,excessAt,directCapMean_plateau 28 (canonical g) (Nat.le_of_not_lt h),
     directCapMean_plateau 28 (canonical g) (by omega : 28 ≤ q+1)]
   grind
theorem rising_tail : RisingPrice exactTail:=by
 intro g
 have rise:=excess_rising g
 refine ⟨factor g, excessAt g, factor_nn g, nonnegQ_of_zero_rising (excess_zero g (by decide)) rise,
   rise,?_⟩
 intro s hs
 rw [exactTail,grid_eq s hs]
 apply congrArg (factor g * ·)
 exact (reduction (n:=B1.N) (mass s g) (localMean g) (directCapMean 28 (canonical g))
   (by decide) (fun _ h ↦ cap_agrees h frozenBooks baseTarget (rep g))
   (fun _ h ↦ directCapMean_plateau 28 (canonical g) h)).symm
theorem mean_from_grid (h : Grid exactMean Frozen.capMean) :
  ∀ (y : Target) (E : List Position),E.Nodup→ B1.Y1 ≤ retained E→
   meanCharge y E ≤ Frozen.capMean :=
 mean_twelve.mpr ((twelve_iff _ _).mpr (of_grid rising_mean h))
theorem margin_from_grid (h : Grid exactMargin marginLimit) :
  ∀ (y : Target) (E : List Position),E.Nodup→ B1.Y1 ≤ retained E→
   marginCharge y E ≤ 3543691525 / 2^34 :=
 margin_twelve.mpr ((twelve_iff _ _).mpr (of_grid rising_margin h))
theorem tail_from_grid (h : Grid exactTail Frozen.loss) :
  ∀ (y : Target) (E : List Position),E.Nodup→ B1.Y1 ≤ retained E→
   highCharge y E ≤ Frozen.loss :=
 tail_twelve.mpr ((twelve_iff _ _).mpr (of_grid rising_tail h))
theorem clip_from_grid (h : Exact Grid) :
  DirectClipInputsAtFullN frozenBooks B1.Y1 Frozen.loss :=
 ⟨loss_nonneg,mean_from_grid h.1,margin_from_grid h.2.1,tail_from_grid h.2.2⟩
end A156.G2.ClipBridge.Pop
end
end
section
noncomputable section
namespace A156.G2.ClipBridge.Pop
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open Candidate.Scheme.A156.ClipMass Candidate.Scheme.A156.ClipMean
open Candidate.Scheme.A156.ClipTail
theorem nn_mass (g : Owner) (q : Nat) : 0 ≤ mass B1.Y1 g q:=by
 have hpos:=Rat.natCast_pos.mpr y1_pos
 apply C4.binomPMF_nonneg
 · rw [Rat.div_def]
   exact Rat.mul_nonneg Rat.natCast_nonneg (C4.rat_inv_nonneg_of_pos hpos)
 · exact (C4.rat_div_le_one_iff hpos).mpr (Rat.natCast_le_natCast.mpr (slot_small g))
theorem unit_mass (g : Owner) : total (mass B1.Y1 g) (B1.N+1)=1 :=
 mass_total B1.Y1 (Nat.le_refl _) g
theorem full_mono {u v : Row} (h : ∀ g,u g ≤ v g) : full u ≤ full v :=
  rat_add_le_add
    (rat_add_le_add (Rat.mul_le_mul_of_nonneg_left (h .u16) Rat.natCast_nonneg)
      (Rat.mul_le_mul_of_nonneg_left (h .u32) Rat.natCast_nonneg))
    (Rat.mul_le_mul_of_nonneg_left (h .u64) Rat.natCast_nonneg)
end A156.G2.ClipBridge.Pop
end
end
section
noncomputable section
namespace A156.G2.ClipBridge.Pop
open A156.G2.Thinning
open A156.C4 (Owner)
open Candidate.Scheme.A156.ClipMass
theorem pmf_balance (n w s q : Nat) (hs : 0 < s) (hw : w ≤ s) (hq : q ≤ n) :
   C4.binomPMF n ((w : Rat)/(s : Rat)) q * ((n-q : Nat) : Rat) * (w : Rat) =
   C4.binomPMF n ((w : Rat)/(s : Rat)) (q+1) * ((q+1 : Nat) : Rat) * ((s-w : Nat) : Rat):=by
 have pos : (0 : Rat) < s:=Rat.natCast_pos.mpr hs
 by_cases eq : q=n
 · subst q
   have zero : C4.natChoose n (n+1)=0:=C4.natChoose_eq_zero_of_lt (by omega)
   simp only [C4.binomPMF, zero, Nat.sub_self, show ((0 : Nat) : Rat) = 0 by rfl,
     Rat.mul_zero,Rat.zero_mul]
 have ratio:=congrArg (Nat.cast (R:=Rat)) (C4.natChoose_succ_right n q)
 rw [Rat.natCast_mul,Rat.natCast_mul] at ratio
 let p:=(w : Rat)/(s : Rat)
 have sw : (w : Rat)=(s : Rat) * p:=by
   unfold p
   rw [Rat.div_def,Rat.mul_comm (w : Rat),← Rat.mul_assoc,
     Rat.mul_inv_cancel _ (Rat.ne_of_gt pos),Rat.one_mul]
 have sc : ((s-w : Nat) : Rat)=(s : Rat)*(1-p):=by rw [cast_diff hw]; grind
 have exponent : n-q=n-(q+1)+1:=by omega
 change (C4.natChoose n q : Rat) * p^q * (1-p)^(n-q) * ((n-q : Nat) : Rat) * (w : Rat) =
   (C4.natChoose n (q+1) : Rat) * p^(q+1) * (1-p)^(n-(q+1)) *
     ((q+1 : Nat) : Rat) * ((s-w : Nat) : Rat)
 rw [show (1-p)^(n-q) = (1-p)^(n-(q+1))*(1-p) by rw [exponent, Rat.pow_succ],
   Rat.pow_succ p q,sc]
 have a:=congrArg (fun t ↦ t * p^q * (1-p)^(n-(q+1)) * (1-p) * (w : Rat)) ratio
 have b:=congrArg (fun t ↦ (C4.natChoose n (q+1) : Rat) * ((q+1 : Nat) : Rat) *
   p^q * (1-p)^(n-(q+1)) * (1-p) * t) sw
 grind
def left (s : Nat) (g : Owner) (v : Nat→ Rat) (q : Nat) :=
 ((q : Rat) * ((s-g.slot : Nat) : Rat)) * v q
def right (g : Owner) (v : Nat→ Rat) (q : Nat) :=
 (((B1.N-q : Nat) : Rat) * (g.slot : Rat)) * v (q+1)
theorem linked (s : Nat) (hs : B1.Y1 ≤ s) (g : Owner) (v : Nat→ Rat) {q : Nat}
    (hq : q ≤ B1.N) :
    mass s g q * right g v q=mass s g (q+1) * left s g v (q+1):=by
  have h:=pmf_balance B1.N g.slot s q (Nat.lt_of_lt_of_le y1_pos hs)
    (Nat.le_trans (slot_small g) hs) hq
  unfold mass right left
  simp only [← Rat.mul_assoc]
  exact congrArg (· * v (q+1)) h
theorem mass_nn_at (s : Nat) (hs : B1.Y1 ≤ s) (g : Owner) (q : Nat) :
   0 ≤ mass s g q:=by
 have hpos:=Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le y1_pos hs)
 apply C4.binomPMF_nonneg
 · rw [Rat.div_def]
   exact Rat.mul_nonneg Rat.natCast_nonneg (C4.rat_inv_nonneg_of_pos hpos)
 · exact (C4.rat_div_le_one_iff hpos).mpr
     (Rat.natCast_le_natCast.mpr (Nat.le_trans (slot_small g) hs))
def Cert (s : Nat) (g : Owner) (f : Nat→ Rat) (cap : Rat) (v : Nat→ Rat) : Prop :=
 ∀ q,q ≤ B1.N→ f q + right g v q ≤ cap + left s g v q
theorem telescope {s : Nat} (hs : B1.Y1 ≤ s) {g : Owner} {f : Nat→ Rat} {cap : Rat}
    {v : Nat→ Rat} (h : Cert s g f cap v) (k : Nat) (hk : k ≤ B1.N + 1) :
    total (fun q ↦ mass s g q * f q) k + mass s g k * left s g v k ≤ total (mass s g) k * cap:=by
  induction k with
  | zero =>
    simp only [total, left, show ((0 : Nat) : Rat) = 0 by rfl, Rat.zero_mul,
      Rat.mul_zero,Rat.zero_add]
    exact Rat.le_refl
  | succ k ih =>
    have le : k ≤ B1.N:=by omega
    have cur:=ih (by omega)
    have step:=Rat.mul_le_mul_of_nonneg_left (h k le) (mass_nn_at s hs g k)
    rw [total,total,← linked s hs g v le]
    grind
theorem certified {s : Nat} (hs : B1.Y1 ≤ s) {g : Owner} {f : Nat→ Rat} {cap : Rat}
    {v : Nat→ Rat} (h : Cert s g f cap v) : average s g.slot B1.N f ≤ cap:=by
  have zero : mass s g (B1.N+1)=0:=by
    rw [mass,C4.binomPMF,C4.natChoose_eq_zero_of_lt (Nat.lt_succ_self _),
      show ((0 : Nat) : Rat)=0 by rfl,Rat.zero_mul,Rat.zero_mul]
  have last:=telescope hs h (B1.N+1) (Nat.le_refl _)
  rw [zero,Rat.zero_mul,Rat.add_zero,mass_total s hs g,Rat.one_mul] at last
  rwa [grid_eq s hs g]
end A156.G2.ClipBridge.Pop
end
end
section
noncomputable section
namespace A156.G2.ClipBridge.Pop.Beyond
open A156.G2.Thinning
open A156.C4 (Owner)
open Candidate.Scheme.A156.ClipMass
def scale : Nat:=2^320
def slack : Nat:=2^75
def room : Nat:=128 * B1.Y1 - B1.N * 36
def stepSize (q : Nat):=q * (B1.Y1 - 36)
def down : Nat→ Nat
 | 0=>scale / room + 1
 | k+1 =>
  let q:=128 - (k+1)
  (B1.N-q)*36*down k / stepSize q + 1
def aux (q : Nat):=if q ≤ 14 then 0 else down (128-q)
def fee (q : Nat) : Nat:=if 128 ≤ q then scale else 0
theorem base : (B1.N-14)*36*aux 15 ≤ slack:=by decide +kernel
theorem rim {q : Nat} (h : 15 ≤ q) (k : q < 128) :
    (B1.N-q)*36*aux (q+1) ≤ stepSize q * aux q:=by
  have pp : 0 < stepSize q:=Nat.mul_pos (by omega) (by decide)
  rw [aux, if_neg (by omega : ¬q+1 ≤ 14), aux, if_neg (by omega : ¬q ≤ 14),
    show 128-q=128-(q+1)+1 by omega,down]
  rw [show 128-(128-(q+1)+1)=q by omega]
  exact Nat.le_of_lt (Nat.lt_mul_div_succ _ pp)
theorem far {q : Nat} (h : 128 ≤ q) (u : q ≤ B1.N) :
    scale + (B1.N-q)*36*aux (q+1) ≤ stepSize q * aux q:=by
  have pos : 0 < room:=by decide
  have first : scale ≤ room * down 0:=Nat.le_of_lt (Nat.lt_mul_div_succ scale pos)
  have second : room + (B1.N-q)*36 ≤ stepSize q:=by
    unfold room stepSize B1.Y1 B1.N
    unfold B1.N at u
    omega
  have step:=Nat.mul_le_mul_right (down 0) second
  rw [Nat.add_mul] at step
  rw [aux, if_neg (by omega : ¬q+1 ≤ 14), Nat.sub_eq_zero_of_le (by omega : 128 ≤ q+1),
    aux,if_neg (by omega : ¬q ≤ 14),Nat.sub_eq_zero_of_le h]
  exact Nat.le_trans (Nat.add_le_add_right first _) step
theorem certificate (q : Nat) (hq : q ≤ B1.N) :
   fee q + (B1.N-q)*36*aux (q+1) ≤ slack + stepSize q * aux q:=by
 by_cases big : 128 ≤ q
 · rw [fee,if_pos big]
   exact Nat.le_trans (far big hq) (Nat.le_add_left _ _)
 rw [fee,if_neg big,Nat.zero_add]
 by_cases small : q ≤ 14
 · by_cases hit : q=14
   · subst q
     exact Nat.le_trans base (Nat.le_add_right _ _)
   · rw [aux, if_pos (by omega : q+1 ≤ 14), Nat.mul_zero]
     exact Nat.zero_le _
 · exact Nat.le_trans (rim (by omega) (by omega)) (Nat.le_add_left _ _)
theorem slots (s : Nat) (hs : B1.Y1 ≤ s) (g : Owner) (q : Nat) (hq : q ≤ B1.N) :
  fee q + (B1.N-q)*g.slot*aux (q+1) ≤ slack + q*(s-g.slot)*aux q:=by
 have maxw : g.slot ≤ 36:=by cases g <;> decide
 have le : B1.Y1-36 ≤ s-g.slot:=by omega
 have r:=Nat.mul_le_mul_right (aux (q+1)) (Nat.mul_le_mul_left (B1.N-q) maxw)
 have l:=Nat.mul_le_mul_right (aux q) (Nat.mul_le_mul_left q le)
 exact Nat.le_trans (Nat.add_le_add_left r _)
  (Nat.le_trans (certificate q hq) (Nat.add_le_add_left l _))
end A156.G2.ClipBridge.Pop.Beyond
end
end
section
noncomputable section
namespace A156.G2.ClipBridge.Pop.Beyond
open A156.G2.Thinning
open A156.C4 (Owner)
open Candidate.Scheme.A156.ClipMass
theorem cash (s : Nat) (hs : B1.Y1 ≤ s) (g : Owner) :
  Cert s g (fun q ↦ (fee q : Rat)) (slack : Rat) (fun q ↦ (aux q : Rat)):=by
 intro q hq
 have h:=Rat.natCast_le_natCast.mpr (slots s hs g q hq)
 simp only [Rat.natCast_add,Rat.natCast_mul] at h
 exact h
theorem tail_avg (s : Nat) (hs : B1.Y1 ≤ s) (g : Owner) :
  average s g.slot B1.N (fun q ↦ (fee q : Rat)) =
   (1 - total (mass s g) 128) * (scale : Rat):=by
 have k : 128 ≤ B1.N+1:=by decide
 have endFee (q : Nat) (hq : 128 ≤ q) : fee q=fee 128:=by
  rw [fee,if_pos hq,fee,if_pos (Nat.le_refl _)]
 have start : total (fun q ↦ mass s g q * (fee q : Rat)) 128=0:=by
  apply vanishes
  intro q hq
  rw [fee,if_neg (Nat.not_le.mpr hq),show ((0 : Nat) : Rat)=0 by rfl,Rat.mul_zero]
 rw [grid_eq s hs,plateau _ _ k (mass_total s hs g)
   (fun q h ↦ congrArg Nat.cast (endFee q h)),
  capped,start,Rat.zero_add,fee,if_pos (Nat.le_refl _)]
theorem omitted (s : Nat) (hs : B1.Y1 ≤ s) (g : Owner) :
  1 - total (mass s g) 128 ≤ 1 / 2^245:=by
 have h:=certified hs (cash s hs g)
 rw [tail_avg s hs g] at h
 apply Rat.le_of_mul_le_mul_right _ (show (0 : Rat) < (scale : Rat) by decide +kernel)
 exact Rat.le_trans h (by decide +kernel)
def remainder (s : Nat) (g : Owner):=factor g * (1 - total (mass s g) 128)
theorem remainder_nn (s : Nat) (hs : B1.Y1 ≤ s) (g : Owner) :
   0 ≤ remainder s g:=by
 have h := prefix_le_one _ (B1.N+1) 128 (by decide)
   (mass_total s hs g) (mass_nn_at s hs g)
 exact Rat.mul_nonneg (factor_nn g) ((Rat.le_iff_sub_nonneg _ _).mp h)
theorem all_owners (s : Nat) (hs : B1.Y1 ≤ s) :
  full (remainder s) ≤ 1 / 2^134:=by
 have step : ∀ g,remainder s g ≤ factor g * (1 / 2^245) :=
  fun g ↦ Rat.mul_le_mul_of_nonneg_left (omitted s hs g) (factor_nn g)
 exact Rat.le_trans (full_mono step) (by decide +kernel)
end A156.G2.ClipBridge.Pop.Beyond
end
end
section
noncomputable section
namespace A156.G2.ClipBridge.Pop.Beyond
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open Candidate.Scheme.A156.ClipMass Candidate.Scheme.A156.ClipTail
def through127 : Cost:=fun s g ↦
 factor g * spanSum (fun q ↦ mass s g q * (localMean g q - localMean g 28)) 29 128
theorem excess_nn (g : Owner) {q : Nat} (hq : 28 ≤ q) :
    0 ≤ localMean g q - localMean g 28:=by
  have h:=nonnegQ_of_zero_rising (excess_zero g (by decide)) (excess_rising g) q
  rw [excessAt,directCapMean_plateau 28 (canonical g) hq,canonical,
    cap_agrees (Nat.le_refl 28)] at h
  exact h
theorem zero_span (a b : Nat) : spanSum (fun _ ↦ (0 : Rat)) a b=0 :=
 vanishes (fun _ _ ↦ rfl)
theorem trunc_le (s : Nat) (hs : B1.Y1 ≤ s) (g : Owner) :
  through127 s g ≤ exactTail s g:=by
 let f:=fun q ↦ mass s g q * (localMean g q - localMean g 28)
 have k : 128 ≤ B1.N+1:=by decide
 have h : 0 ≤ spanSum f 128 (B1.N+1):=by
  rw [← zero_span 128 (B1.N+1)]
  apply span_le
  intro q hq _
  exact Rat.mul_nonneg (mass_nn_at s hs g q) (excess_nn g (by omega))
 apply Rat.mul_le_mul_of_nonneg_left _ (factor_nn g)
 rw [tail,span_add (by decide : 29 ≤ 128) k]
 have z : spanSum f 29 128 + 0 ≤ spanSum f 29 128 + spanSum f 128 (B1.N+1) :=
  Rat.add_le_add_left.mpr h
 rw [Rat.add_zero] at z
 exact z
theorem trunc_ge (s : Nat) (hs : B1.Y1 ≤ s) (g : Owner) :
   exactTail s g ≤ through127 s g + remainder s g:=by
 have k : 128 ≤ B1.N+1:=by decide
 have head := to_finite (mass s g) (localMean g) (by decide : 29 ≤ 128) k
   (mass_total s hs g) (fun q _ _ ↦ mass_nn_at s hs g q)
   (fun q _ _ ↦ direct_le_one (canonical g) q)
 have price : 1 - localMean g 28 ≤ 1:=by
   have h : 0 ≤ localMean g 28:=direct_nonneg (canonical g) _
   grind
 have cap:=Rat.mul_le_mul_of_nonneg_left price (remainder_nn s hs g)
 unfold remainder at cap
 rw [Rat.mul_one] at cap
 have out:=Rat.mul_le_mul_of_nonneg_left head (factor_nn g)
 unfold Candidate.Scheme.A156.ClipTail.upper at out
 rw [Rat.mul_add,← Rat.mul_assoc] at out
 exact Rat.le_trans out (Rat.add_le_add_left.mpr cap)
theorem grid_error (s : Nat) (hs : B1.Y1 ≤ s) :
  full (through127 s) ≤ full (exactTail s) ∧
  full (exactTail s) ≤ full (through127 s) + 1 / 2^134:=by
 refine ⟨full_mono (trunc_le s hs),?_⟩
 have h:=full_mono (trunc_ge s hs)
 have add (f g : Row) : full (fun i ↦ f i + g i)=full f + full g:=by
  unfold full bill
  grind
 rw [add] at h
 exact Rat.le_trans h (Rat.add_le_add_left.mpr (all_owners s hs))
theorem tail_from_99 (h : full (through127 B1.Y1) ≤ Frozen.loss - 1 / 2^134) :
  ∀ (y : Target) (E : List Position),E.Nodup→ B1.Y1 ≤ retained E→
   highCharge y E ≤ Frozen.loss:=by
 apply tail_from_grid
 exact Rat.le_trans (grid_error _ (Nat.le_refl _)).2 (by grind)
theorem three_grid_checks
  (mean : Grid exactMean Frozen.capMean) (margin : Grid exactMargin marginLimit)
  (high : full (through127 B1.Y1) ≤ Frozen.loss - 1 / 2^134) :
  DirectClipInputsAtFullN frozenBooks B1.Y1 Frozen.loss :=
 ⟨loss_nonneg,mean_from_grid mean,margin_from_grid margin,tail_from_99 high⟩
end A156.G2.ClipBridge.Pop.Beyond
end
end
section
noncomputable section
namespace A156.G2.ClipBridge.Pop.ShortTail
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer
open A156.C4 (Owner)
open Candidate.Scheme.A156.ClipMass Candidate.Scheme.A156.ClipTail
def cost (s : Nat) (g : Owner) (q : Nat):=mass s g q * localMean g q
def diff (s : Nat) (g : Owner) (q : Nat):=mass s g q * (localMean g q - localMean g 28)
def Fits (k r : Nat) (g : Owner) :=
 46 ≤ k∧(r+1)*B1.N*g.slot ≤ r*(k+1-46)*(B1.Y1-g.slot)
theorem step {s : Nat} (hs : B1.Y1 ≤ s) (g : Owner) {q k r : Nat} (h : Fits k r g)
    (lo : k ≤ q) (hi : q ≤ B1.N) :
    ((r : Rat)+1) * cost s g (q+1) ≤ (r : Rat) * cost s g q:=by
  have hk:=h.1
  have hw : g.slot < B1.Y1:=by cases g <;> decide
  have ha : (0 : Rat) < ((q+1-46 : Nat) : Rat):=Rat.natCast_pos.mpr (by omega)
  have hc : (0 : Rat) < ((s-g.slot : Nat) : Rat):=Rat.natCast_pos.mpr (by omega)
  have b:=pmf_balance B1.N g.slot s q (Nat.lt_of_lt_of_le y1_pos hs)
    (Nat.le_trans (slot_small g) hs) hi
  rw [Rat.mul_assoc] at b
  have grow:=Deletion.growth (canonical g) q
  rw [← show ((46 : Nat) : Rat)=46 by rfl,← cast_diff (by omega : 46 ≤ q+1)] at grow
  exact Deletion.contract (mass_nn_at s hs g q) (mass_nn_at s hs g (q+1))
    (direct_nonneg (canonical g) q) Rat.natCast_nonneg ha hc grow b
    (Deletion.gap_rat lo hs h.2)
theorem running (f : Nat→ Rat) (c : Rat) (k n : Nat)
  (h : ∀ q,k ≤ q→ q < k+n→ (c+1) * f (q+1) ≤ c * f q) :
  total (fun i ↦ f (k+1+i)) n + c * f (k+n) ≤ c * f k:=by
 induction n with
 | zero=>rw [total,Nat.add_zero,Rat.zero_add]; exact Rat.le_refl
 | succ n ih =>
  have prev:=ih (fun q l u ↦ h q l (by omega))
  have next:=h (k+n) (by omega) (by omega)
  rw [total,show k+1+n=k+n+1 by omega,Nat.add_succ]
  grind
theorem remaining {s : Nat} (hs : B1.Y1 ≤ s) (g : Owner) {k r : Nat} (h : Fits k r g)
    (hi : k ≤ B1.N) :
    spanSum (cost s g) (k+1) (B1.N+1) ≤ (r : Rat) * cost s g k:=by
  let n:=B1.N+1-(k+1)
  have endpt : k+n=B1.N:=by unfold n; omega
  have a:=running (cost s g) (r : Rat) k n (fun q l u ↦ step hs g h l (by omega))
  have nn : 0 ≤ (r : Rat) * cost s g (k+n) :=
    Rat.mul_nonneg Rat.natCast_nonneg
      (Rat.mul_nonneg (mass_nn_at s hs g _) (direct_nonneg (canonical g) _))
  have b:=(Rat.add_le_add_left (c:=total (fun i ↦ cost s g (k+1+i)) n)).mpr nn
  rw [Rat.add_zero] at b
  exact Rat.le_trans b a
def explicitSum (s : Nat) (g : Owner) (k : Nat):=spanSum (diff s g) 29 (k+1)
def cover (s : Nat) (g : Owner) (k r : Nat) :=
 factor g * (explicitSum s g k + (r : Rat) * cost s g k)
theorem bounded {s : Nat} (hs : B1.Y1 ≤ s) (g : Owner) {k r : Nat}
    (h : Fits k r g) (hi : k ≤ B1.N) :
    exactTail s g ≤ cover s g k r:=by
  have lo:=h.1
  have cmp : spanSum (diff s g) (k+1) (B1.N+1) ≤ spanSum (cost s g) (k+1) (B1.N+1):=by
    apply span_le
    intro q _ _
    have nn : 0 ≤ localMean g 28:=direct_nonneg (canonical g) _
    exact Rat.mul_le_mul_of_nonneg_left (show localMean g q - localMean g 28 ≤ localMean g q
      by grind) (mass_nn_at s hs g q)
  change factor g * spanSum (diff s g) 29 (B1.N+1) ≤ _
  rw [span_add (by omega : 29 ≤ k+1) (by omega : k+1 ≤ B1.N+1)]
  exact Rat.mul_le_mul_of_nonneg_left
    (Rat.add_le_add_left.mpr (Rat.le_trans cmp (remaining hs g h hi))) (factor_nn g)
def multiplier : Owner→ Nat
 | .u16=>2
 | .u32=>2
 | .u64=>3
theorem fit64 (g : Owner) : Fits 64 (multiplier g) g:=by
 unfold Fits
 cases g <;> decide +kernel
theorem fit74 (g : Owner) : Fits 74 1 g:=by
 unfold Fits
 cases g <;> decide +kernel
def at64 : Cost:=fun s g ↦ cover s g 64 (multiplier g)
def at74 : Cost:=fun s g ↦ cover s g 74 1
theorem bound64 (s : Nat) (hs : B1.Y1 ≤ s) (g : Owner) :
  exactTail s g ≤ at64 s g :=
 bounded hs g (fit64 g) (by decide)
theorem bound74 (s : Nat) (hs : B1.Y1 ≤ s) (g : Owner) :
  exactTail s g ≤ at74 s g :=
 bounded hs g (fit74 g) (by decide)
theorem grid (h : Grid at64 Frozen.loss∨Grid at74 Frozen.loss) : Grid exactTail Frozen.loss:=by
 rcases h with h | h
 · exact Rat.le_trans (full_mono (bound64 _ (Nat.le_refl _))) h
 · exact Rat.le_trans (full_mono (bound74 _ (Nat.le_refl _))) h
theorem field (h : Grid at64 Frozen.loss∨Grid at74 Frozen.loss) :
  ∀ (y : Target) (E : List Position),E.Nodup→ B1.Y1 ≤ retained E→
   highCharge y E ≤ Frozen.loss :=
 tail_from_grid (grid h)
end A156.G2.ClipBridge.Pop.ShortTail
end
end
section
abbrev Candidate.Scheme.Evo.Gdaf478447404fdfb057e348d95a354192e3d6ab357512a19c1855463e973c970 : Prop:=(
 (∀ s : Nat,A156.G2.Thinning.B1.Y1 ≤ s→ ∀ g : A156.C4.Owner,
   A156.G2.ClipBridge.Pop.exactTail s g ≤ A156.G2.ClipBridge.Pop.ShortTail.at64 s g ∧
   A156.G2.ClipBridge.Pop.exactTail s g ≤ A156.G2.ClipBridge.Pop.ShortTail.at74 s g) ∧
  ((A156.G2.ClipBridge.Pop.Grid A156.G2.ClipBridge.Pop.ShortTail.at64 A156.Frozen.loss ∨
   A156.G2.ClipBridge.Pop.Grid A156.G2.ClipBridge.Pop.ShortTail.at74 A156.Frozen.loss)→
   ∀ (y : A156.Sampling.Target) (E : List A156.Sampling.Position),E.Nodup→
    A156.G2.Thinning.B1.Y1 ≤ A156.Tail.retained E→
     A156.G2.ClipBridge.highCharge y E ≤ A156.Frozen.loss)
)
end
section
theorem Candidate.Scheme.Evo.Rd043460aaaac4b9a4bd73421e08462ca0c14cf986a1ab73fd7547df3aebe7604 : Candidate.Scheme.Evo.Gdaf478447404fdfb057e348d95a354192e3d6ab357512a19c1855463e973c970 :=
 show (
 (∀ s : Nat,A156.G2.Thinning.B1.Y1 ≤ s→ ∀ g : A156.C4.Owner,
   A156.G2.ClipBridge.Pop.exactTail s g ≤ A156.G2.ClipBridge.Pop.ShortTail.at64 s g ∧
   A156.G2.ClipBridge.Pop.exactTail s g ≤ A156.G2.ClipBridge.Pop.ShortTail.at74 s g) ∧
  ((A156.G2.ClipBridge.Pop.Grid A156.G2.ClipBridge.Pop.ShortTail.at64 A156.Frozen.loss ∨
   A156.G2.ClipBridge.Pop.Grid A156.G2.ClipBridge.Pop.ShortTail.at74 A156.Frozen.loss)→
   ∀ (y : A156.Sampling.Target) (E : List A156.Sampling.Position),E.Nodup→
    A156.G2.Thinning.B1.Y1 ≤ A156.Tail.retained E→
     A156.G2.ClipBridge.highCharge y E ≤ A156.Frozen.loss)
) from (
 ⟨fun s hs g ↦ ⟨A156.G2.ClipBridge.Pop.ShortTail.bound64 s hs g,
   A156.G2.ClipBridge.Pop.ShortTail.bound74 s hs g⟩,
  A156.G2.ClipBridge.Pop.ShortTail.field⟩
)
end
section
theorem Candidate.Scheme.Evo.R4ef639e9afbabb5c01802bb5006b3ba3233621cafe7bf1cc7efa6252f1c68900 : Candidate.Scheme.Evo.Gdaf478447404fdfb057e348d95a354192e3d6ab357512a19c1855463e973c970 :=
 @Candidate.Scheme.Evo.Rd043460aaaac4b9a4bd73421e08462ca0c14cf986a1ab73fd7547df3aebe7604
end
section
noncomputable section
namespace A156.G2.ClipBridge.Pop.Weights
open A156.G2.Thinning
open A156.C4 (Owner)
open Candidate.Scheme.A156.ClipMass
def seed : Owner→ Nat
 | .u16=>0x3d81e4a252a883d4b8148bf3dc7ce50085836302927af85cfe77d269251fd4526222d29f08f12
 | .u32=>0x8c304a3c237647c8be0bf956200286a3eb34abd1baf6804f6a1cfcd68d5b98a3171f427ef75b
 | .u64=>0xd86318e30b644d0ce9254a8cb7679430af166ff2b0867fdbcdbf6ea220f5239c0e58c335d56
def num (g : Owner) (q : Nat):=(B1.N-q)*g.slot
def den (g : Owner) (q : Nat):=(q+1)*(B1.Y1-g.slot)
def sweep (g : Owner) (extra : Nat) : Nat→ Nat × Nat
 | 0=>(seed g,0)
 | q+1 =>
  let z:=sweep g extra q
  (num g q * z.1 / den g q + extra,z.2 + z.1)
theorem norm (g : Owner) : Beyond.scale ≤ (sweep g 0 128).2:=by
 cases g <;> decide +kernel
theorem budget (g : Owner) : (sweep g 1 128).2 ≤ Beyond.scale + 2^21:=by
 cases g <;> decide +kernel
theorem positive (g : Owner) (q : Nat) : 0 < den g q :=
 Nat.mul_pos (Nat.succ_pos _) (by cases g <;> decide)
theorem balance (g : Owner) (q : Nat) (hq : q ≤ B1.N) :
  mass B1.Y1 g q * (num g q : Rat)=mass B1.Y1 g (q+1) * (den g q : Rat):=by
 unfold num den
 simp only [Rat.natCast_mul,← Rat.mul_assoc]
 exact pmf_balance B1.N g.slot B1.Y1 q y1_pos (slot_small g) hq
theorem down (g : Owner) (q : Nat) :
  ((sweep g 0 (q+1)).1 : Rat) * (den g q : Rat) ≤
   ((sweep g 0 q).1 : Rat) * (num g q : Rat):=by
 rw [← Rat.natCast_mul,← Rat.natCast_mul]
 apply Rat.natCast_le_natCast.mpr
 rw [sweep,Nat.mul_comm (sweep g 0 q).1]
 exact Nat.div_mul_le_self _ _
theorem up (g : Owner) (q : Nat) :
  ((sweep g 1 q).1 : Rat) * (num g q : Rat) ≤
   ((sweep g 1 (q+1)).1 : Rat) * (den g q : Rat):=by
 rw [← Rat.natCast_mul,← Rat.natCast_mul]
 apply Rat.natCast_le_natCast.mpr
 rw [sweep,Nat.mul_comm (sweep g 1 q).1,Nat.mul_comm _ (den g q)]
 exact Nat.le_of_lt (Nat.lt_mul_div_succ _ (positive g q))
theorem initial_lower (g : Owner) (q : Nat) (hq : q ≤ B1.N+1) :
  ((sweep g 0 q).1 : Rat) * mass B1.Y1 g 0 ≤ (seed g : Rat) * mass B1.Y1 g q:=by
 induction q with
 | zero=>exact Rat.le_refl
 | succ q ih =>
  have h:=ih (by omega)
  have b:=balance g q (by omega)
  have d:=Rat.mul_le_mul_of_nonneg_right (down g q) (nn_mass g 0)
  have step:=Rat.mul_le_mul_of_nonneg_right h (Rat.natCast_nonneg (a:=num g q))
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr (positive g q))
  rw [Rat.mul_assoc (seed g : Rat),← b,← Rat.mul_assoc (seed g : Rat)]
  have flip (x y z : Rat) : x * y * z=x * z * y:=by
   rw [Rat.mul_assoc,Rat.mul_comm y z,← Rat.mul_assoc]
  rw [flip _ _ (mass B1.Y1 g 0),flip _ (num g q : Rat) (mass B1.Y1 g 0)] at d
  exact Rat.le_trans d step
theorem lower_sum (g : Owner) (q : Nat) (hq : q ≤ B1.N+1) :
   ((sweep g 0 q).2 : Rat) * mass B1.Y1 g 0 ≤
     (seed g : Rat) * total (mass B1.Y1 g) q:=by
 induction q with
 | zero =>
   change ((0 : Nat) : Rat) * _ ≤ _ * 0
   rw [show ((0 : Nat) : Rat)=0 by rfl,Rat.zero_mul,Rat.mul_zero]
   exact Rat.le_refl
 | succ q ih =>
   change (((sweep g 0 q).2 + (sweep g 0 q).1 : Nat) : Rat) * _ ≤ _
   rw [total,Rat.natCast_add,Rat.add_mul,Rat.mul_add]
   exact Rat.le_trans (Rat.add_le_add_right.mpr (ih (by omega)))
     (Rat.add_le_add_left.mpr (initial_lower g q (by omega)))
theorem initial_upper (g : Owner) :
  (Beyond.scale : Rat) * mass B1.Y1 g 0 ≤ (seed g : Rat):=by
 have h : 128 ≤ B1.N+1:=by decide
 have lo:=Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (norm g)) (nn_mass g 0)
 have hi:=Rat.mul_le_mul_of_nonneg_left
  (prefix_le_one _ _ _ h (unit_mass g) (nn_mass g)) (Rat.natCast_nonneg (a:=seed g))
 rw [Rat.mul_one] at hi
 exact Rat.le_trans lo (Rat.le_trans (lower_sum g 128 h) hi)
theorem scaled_le (g : Owner) (q : Nat) (hq : q ≤ B1.N+1) :
  (Beyond.scale : Rat) * mass B1.Y1 g q ≤ ((sweep g 1 q).1 : Rat):=by
 induction q with
 | zero=>exact initial_upper g
 | succ q ih =>
  have b:=balance g q (by omega)
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr (positive g q))
  rw [Rat.mul_assoc,← b,← Rat.mul_assoc]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (ih (by omega)) Rat.natCast_nonneg) (up g q)
def rate (g : Owner) (q : Nat):=((sweep g 1 q).1 : Rat) / (Beyond.scale : Rat)
theorem scale_pos : (0 : Rat) < (Beyond.scale : Rat):=by decide +kernel
theorem unscale (x : Rat) : x / (Beyond.scale : Rat) * (Beyond.scale : Rat)=x:=by
 rw [Rat.div_def,Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt scale_pos),Rat.mul_one]
theorem mass_le (g : Owner) (q : Nat) (hq : q ≤ B1.N+1) :
  mass B1.Y1 g q ≤ rate g q:=by
 apply Rat.le_of_mul_le_mul_right _ scale_pos
 rw [rate,unscale,Rat.mul_comm]
 exact scaled_le g q hq
theorem rate_nn (g : Owner) (q : Nat) : 0 ≤ rate g q:=by
 apply Rat.le_of_mul_le_mul_right _ scale_pos
 rw [rate,unscale,Rat.zero_mul]
 exact Rat.natCast_nonneg
theorem sum_rate (g : Owner) (q : Nat) :
  total (rate g) q * (Beyond.scale : Rat)=((sweep g 1 q).2 : Rat):=by
 induction q with
 | zero=>rw [total,Rat.zero_mul]; rfl
 | succ q ih =>
  rw [total,Rat.add_mul,ih,rate,unscale,← Rat.natCast_add]
  rfl
theorem total_upper (g : Owner) : total (rate g) 128 ≤ 1 + 1 / 2^299:=by
 apply Rat.le_of_mul_le_mul_right _ scale_pos
 rw [sum_rate]
 exact Rat.le_trans (Rat.natCast_le_natCast.mpr (budget g)) (by decide +kernel)
theorem combine {x y a b c : Rat} (top : x ≤ 1 + a) (bot : 1 - y ≤ b)
    (gap : a + b ≤ c) : x - y ≤ c:=by grind
theorem error (g : Owner) :
  total (fun q ↦ rate g q - mass B1.Y1 g q) 128 ≤ 1 / 2^244:=by
 have sub (f h : Nat→ Rat) (n : Nat) :
   total (fun q ↦ f q - h q) n=total f n - total h n:=by
  induction n with
  | zero=>rw [total,total,total,Rat.sub_self]
  | succ n ih=>rw [total,total,total,ih]; grind
 rw [sub]
 have a:=total_upper g
 have b:=Beyond.omitted _ (Nat.le_refl _) g
 have c : (1 / 2^299 : Rat) + 1 / 2^245 ≤ 1 / 2^244:=by decide +kernel
 exact combine a b c
end A156.G2.ClipBridge.Pop.Weights
end
end
section
noncomputable section
namespace A156.G2.ClipBridge.Pop.Weights
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open Candidate.Scheme.A156.ClipMass Candidate.Scheme.A156.ClipMean
theorem prefix_gap (g : Owner) (n : Nat) (hn : n ≤ 128) :
  total (rate g) n - total (mass B1.Y1 g) n ≤ 1 / 2^244:=by
 let d:=fun q ↦ rate g q - mass B1.Y1 g q
 have zero : spanSum (fun _ ↦ (0 : Rat)) n 128=0:=Beyond.zero_span n 128
 have pos : 0 ≤ spanSum d n 128:=by
  rw [← zero]
  exact span_le (fun q _ h ↦ (Rat.le_iff_sub_nonneg _ _).mp (mass_le g q
   (Nat.le_trans (Nat.le_of_lt h) (by decide))))
 have le : total d n ≤ total d 128:=by
  have rhs : total d n + 0 ≤ total d n + spanSum d n 128:=Rat.add_le_add_left.mpr pos
  rw [Rat.add_zero] at rhs
  rw [Candidate.Scheme.A156.ClipMass.split hn d]
  exact rhs
 have diff (f h : Nat→ Rat) (k : Nat) :
   total (fun q ↦ f q - h q) k=total f k - total h k:=by
  induction k with
  | zero=>rw [total,total,total,Rat.sub_self]
  | succ k ih=>rw [total,total,total,ih]; grind
 rw [← diff]
 exact Rat.le_trans le (error g)
def last (g : Owner):=Beyond.scale + 2^76 - (sweep g 1 28).2
def stop (g : Owner):=(last g : Rat) / (Beyond.scale : Rat)
theorem last_eq (g : Owner) :
  (last g : Rat) + ((sweep g 1 28).2 : Rat)=(Beyond.scale : Rat) + ((2^76 : Nat) : Rat):=by
 rw [← Rat.natCast_add,← Rat.natCast_add]
 exact congrArg Nat.cast (show last g + (sweep g 1 28).2=Beyond.scale + 2^76 by
  cases g <;> decide +kernel)
theorem scale_eps : (1 / 2^244 : Rat) * (Beyond.scale : Rat)=((2^76 : Nat) : Rat):=by
 decide +kernel
theorem reserve (g : Owner) : stop g + total (rate g) 28=1 + 1 / 2^244:=by
 have eq : (stop g + total (rate g) 28) * (Beyond.scale : Rat) =
   (1 + 1/2^244) * (Beyond.scale : Rat):=by
  rw [Rat.add_mul,Rat.add_mul,stop,unscale,sum_rate,last_eq,Rat.one_mul,scale_eps]
 have weak {x y : Rat} (h : x=y) : x ≤ y:=h ▸ Rat.le_refl
 exact Rat.le_antisymm (Rat.le_of_mul_le_mul_right (weak eq) scale_pos)
  (Rat.le_of_mul_le_mul_right (weak eq.symm) scale_pos)
theorem residual_upper (g : Owner) :
   1 - total (mass B1.Y1 g) 28 ≤ stop g:=by
 have aux {x y t e : Rat} (h : x - y ≤ e) (k : t + x=1 + e) : 1 - y ≤ t:=by
   grind
 exact aux (prefix_gap g 28 (by decide)) (reserve g)
theorem stop_nonneg (g : Owner) : 0 ≤ stop g :=
 Rat.le_trans ((Rat.le_iff_sub_nonneg _ _).mp (prefix_le_one _ _ _ (by decide)
   (unit_mass g) (nn_mass g))) (residual_upper g)
def clip (g : Owner) (f : Nat→ Rat) :=
 spanSum (fun q ↦ rate g q * f q) 1 28 + stop g * f 28
def tail (g : Owner) (f : Nat→ Rat) :=
 spanSum (fun q ↦ rate g q * f q) 29 128
theorem product {x y a b : Rat} (h : x ≤ y) (nn : 0 ≤ a) (ny : 0 ≤ y) (e : a ≤ b) :
    x * a ≤ y * b :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h nn) (Rat.mul_le_mul_of_nonneg_left e ny)
theorem clip_le (g : Owner) (f u : Nat→ Rat)
   (nn : ∀ q,1 ≤ q→ q ≤ 28→ 0 ≤ f q)
   (b : ∀ q,1 ≤ q→ q ≤ 28→ f q ≤ u q) : row (mass B1.Y1 g) f ≤ clip g u:=by
 apply rat_add_le_add
 · exact span_le (fun q a c ↦ product (mass_le g q
       (Nat.le_trans (Nat.le_of_lt c) (by decide))) (nn q a (Nat.le_of_lt c))
       (rate_nn g q) (b q a (Nat.le_of_lt c)))
 · exact product (residual_upper g) (nn 28 (by decide) (by decide))
     (stop_nonneg g) (b 28 (by decide) (by decide))
theorem mean_upper (g : Owner) (u : Nat→ Rat)
  (b : ∀ q,1 ≤ q→ q ≤ 28→ localMean g q ≤ u q) :
  exactMean B1.Y1 g ≤ factor g * clip g u :=
 Rat.mul_le_mul_of_nonneg_left (clip_le g _ u
  (fun q _ _ ↦ direct_nonneg (canonical g) q) b) (factor_nn g)
theorem nonneg_price (g : Owner) (q : Nat) (hq : q ≤ 28) : 0 ≤ localPrice g q:=by
 rw [localPrice,← margin_split (rep g) q hq]
 exact ellDirectCapMean_nonneg 28 frozen_margin_pos _ (canonical g) q
theorem margin_upper (g : Owner) (u : Nat→ Rat)
  (b : ∀ q,1 ≤ q→ q ≤ 28→ localPrice g q ≤ u q) :
  exactMargin B1.Y1 g ≤ clip g u :=
 clip_le g _ u (fun q _ h ↦ nonneg_price g q h) b
theorem tail_upper (g : Owner) (u : Nat→ Rat)
  (b : ∀ q,29 ≤ q→ q < 128→ localMean g q - localMean g 28 ≤ u q) :
  Beyond.through127 B1.Y1 g ≤ factor g * tail g u:=by
 apply Rat.mul_le_mul_of_nonneg_left _ (factor_nn g)
 exact span_le (fun q a c ↦ product (mass_le g q
  (Nat.le_trans (Nat.le_of_lt c) (by decide)))
  (Beyond.excess_nn g (by omega)) (rate_nn g q) (b q a c))
structure Bounds (m p t : Owner→ Nat→ Rat) : Prop where
 mean : ∀ g q,1 ≤ q→ q ≤ 28→ localMean g q ≤ m g q
 margin : ∀ g q,1 ≤ q→ q ≤ 28→ localPrice g q ≤ p g q
 excess : ∀ g q,29 ≤ q→ q < 128→ localMean g q - localMean g 28 ≤ t g q
structure Paid (m p t : Owner→ Nat→ Rat) : Prop where
 mean : full (fun g ↦ factor g * clip g (m g)) ≤ Frozen.capMean
 margin : full (fun g ↦ clip g (p g)) ≤ marginLimit
 excess : full (fun g ↦ factor g * tail g (t g)) ≤ Frozen.loss - 1 / 2^134
theorem rounded {m p t : Owner→ Nat→ Rat} (h : Bounds m p t) (b : Paid m p t) :
    DirectClipInputsAtFullN frozenBooks B1.Y1 Frozen.loss :=
  Beyond.three_grid_checks
    (Rat.le_trans (full_mono (fun g ↦ mean_upper g _ (h.mean g))) b.mean)
    (Rat.le_trans (full_mono (fun g ↦ margin_upper g _ (h.margin g))) b.margin)
    (Rat.le_trans (full_mono (fun g ↦ tail_upper g _ (h.excess g))) b.excess)
end A156.G2.ClipBridge.Pop.Weights
end
end
section
noncomputable section
namespace A156.G2.ClipBridge.Pop.Weights
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open Candidate.Scheme.A156.ClipMass Candidate.Scheme.A156.ClipMean
abbrev Table:=Owner→ Nat→ Nat
def value (x : Nat):=(x : Rat) / (Beyond.scale : Rat)
def values (m : Table) (g : Owner) (q : Nat):=value (m g q)
def coeff (g : Owner) (q : Nat):=(sweep g 1 q).1
def dot (a f : Nat→ Nat) (off : Nat) : Nat→ Nat
 | 0=>0
 | n+1=>dot a f off n + a (off+n) * f (off+n)
def prefixInt (m : Table) (g : Owner) :=
 dot (coeff g) (m g) 1 27 + last g * m g 28
def excessInt (m : Table) (g : Owner):=dot (coeff g) (m g) 29 99
def census (h : Owner→ Nat) : Nat :=
 Owner.u16.fullPos * h .u16 + Owner.u32.fullPos * h .u32 + Owner.u64.fullPos * h .u64
def weighted (h : Owner→ Nat) (g : Owner):=C4.zNum * g.slot * h g
def meanTotal (m : Table):=census (weighted (prefixInt m))
def marginTotal (m : Table):=census (prefixInt m)
def excessTotal (t : Table):=census (weighted (excessInt t))
def plainUnit : Rat:=(Beyond.scale : Rat)⁻¹ * (Beyond.scale : Rat)⁻¹
def ownerUnit : Rat:=(((2^22 * C4.Y0 : Nat) : Rat)⁻¹) * plainUnit
theorem mul_value (x y : Nat) :
  value x * value y=((x*y : Nat) : Rat) * plainUnit:=by
 unfold value plainUnit
 rw [Rat.div_def,Rat.div_def,Rat.natCast_mul]
 grind
theorem dot_eq (a f : Nat→ Nat) (off n : Nat) :
  total (fun i ↦ value (a (off+i)) * value (f (off+i))) n =
   (dot a f off n : Rat) * plainUnit:=by
 induction n with
 | zero =>
  rw [total,dot,show ((0 : Nat) : Rat)=0 by rfl,Rat.zero_mul]
 | succ n ih =>
  rw [total,ih,dot,Rat.natCast_add,Rat.add_mul,mul_value]
theorem prefix_eq (m : Table) (g : Owner) :
  clip g (values m g)=(prefixInt m g : Rat) * plainUnit:=by
 change total (fun i ↦ value (coeff g (1+i)) * value (m g (1+i))) 27 +
  value (last g) * value (m g 28)=_
 rw [dot_eq,mul_value,prefixInt,Rat.natCast_add,Rat.add_mul]
theorem excess_eq (t : Table) (g : Owner) :
  tail g (values t g)=(excessInt t g : Rat) * plainUnit :=
 dot_eq (coeff g) (t g) 29 99
theorem census_eq (h : Owner→ Nat) (c : Rat) :
  full (fun g ↦ (h g : Rat) * c)=(census h : Rat) * c:=by
 unfold full bill census
 simp only [Rat.natCast_mul,Rat.natCast_add,Rat.add_mul,Rat.mul_assoc]
theorem weight_eq (g : Owner) : factor g =
  ((C4.zNum*g.slot : Nat) : Rat) * ((2^22*C4.Y0 : Nat) : Rat)⁻¹ := by
 cases g <;> decide +kernel
theorem weighted_eq (h : Owner→ Nat) (g : Owner) :
  factor g * ((h g : Rat) * plainUnit)=(weighted h g : Rat) * ownerUnit:=by
 rw [weighted,ownerUnit,Rat.natCast_mul,weight_eq]
 grind
theorem mean_eq (m : Table) :
  full (fun g ↦ factor g * clip g (values m g))=(meanTotal m : Rat) * ownerUnit:=by
 rw [meanTotal,← census_eq]
 apply congrArg full
 funext g
 rw [prefix_eq,weighted_eq]
theorem margin_eq (m : Table) :
  full (fun g ↦ clip g (values m g))=(marginTotal m : Rat) * plainUnit:=by
 rw [marginTotal,← census_eq]
 apply congrArg full
 funext g
 rw [prefix_eq]
theorem excess_eq_full (t : Table) :
  full (fun g ↦ factor g * tail g (values t g))=(excessTotal t : Rat) * ownerUnit:=by
 rw [excessTotal,← census_eq]
 apply congrArg full
 funext g
 rw [excess_eq,weighted_eq]
end A156.G2.ClipBridge.Pop.Weights
end
end
section
noncomputable section
namespace A156.G2.ClipBridge.Pop.Weights
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open Candidate.Scheme.A156.ClipMass Candidate.Scheme.A156.ClipMean
def meanAllowance : Nat :=
 0x5f7d39fd36f7e3d1cc100e6afcce1c58255b035bd512ec6bce8533b107746887a8d64d7f0ed3d859c8c9320d9945b6c3760bf5d78811b1d92b7fe08aefb2aae297396d0917d6b65a9a8049667b5f1bef49cf56eac8605681
def marginAllowance : Nat :=
 0x34ce1c4140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def excessAllowance : Nat :=
 0x5ec632c1f42bb6672fba01eeed8904f44da5cdd50a88effe2a3cea6c1a048e043a2163fdd65a14488c60cbf2b239a38fbca1059ea57214f0520d130df9bdc69f8c21e1d2178f68be2f7b17ce52deca25529fe004b7f5a5
def ExactFloor (n : Nat) (cost bound : Rat) : Prop :=
 (n : Rat) * cost ≤ bound∧bound < ((n+1 : Nat) : Rat) * cost
theorem mean_floor : ExactFloor meanAllowance ownerUnit Frozen.capMean:=by
 unfold ExactFloor
 decide +kernel
theorem margin_floor : ExactFloor marginAllowance plainUnit marginLimit:=by
 unfold ExactFloor
 decide +kernel
theorem excess_floor : ExactFloor excessAllowance ownerUnit (Frozen.loss - 1 / 2^134):=by
 unfold ExactFloor
 decide +kernel
theorem iff_bound {n : Nat} {cost bound : Rat} (h : ExactFloor n cost bound)
    (p : 0 ≤ cost) (x : Nat) : (x : Rat) * cost ≤ bound ↔ x ≤ n:=by
  constructor
  · intro b
    apply Classical.byContradiction
    intro hn
    have k : n+1 ≤ x:=by omega
    have bad:=Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr k) p
    exact (Rat.not_le.mpr h.2) (Rat.le_trans bad b)
  · intro k
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr k) p) h.1
theorem mean_iff (m : Table) :
  full (fun g ↦ factor g * clip g (values m g)) ≤ Frozen.capMean ↔
  meanTotal m ≤ meanAllowance:=by
 rw [mean_eq]
 exact iff_bound mean_floor (by decide +kernel) _
theorem margin_iff (p : Table) :
  full (fun g ↦ clip g (values p g)) ≤ marginLimit ↔
  marginTotal p ≤ marginAllowance:=by
 rw [margin_eq]
 exact iff_bound margin_floor (by decide +kernel) _
theorem excess_iff (t : Table) :
  full (fun g ↦ factor g * tail g (values t g)) ≤ Frozen.loss - 1 / 2^134 ↔
  excessTotal t ≤ excessAllowance:=by
 rw [excess_eq_full]
 exact iff_bound excess_floor (by decide +kernel) _
def MeanRows (m : Table) : Prop :=
 ∀ g q,1 ≤ q→ q ≤ 28→ localMean g q ≤ values m g q
def MarginRows (p : Table) : Prop :=
 ∀ g q,1 ≤ q→ q ≤ 28→ localPrice g q ≤ values p g q
def ExcessRows (t : Table) : Prop :=
 ∀ g q,29 ≤ q→ q < 128→ localMean g q - localMean g 28 ≤ values t g q
theorem mean_grid (m : Table) (h : MeanRows m) (pay : meanTotal m ≤ meanAllowance) :
  Grid exactMean Frozen.capMean :=
 Rat.le_trans (full_mono (fun g ↦ mean_upper g _ (h g))) ((mean_iff m).mpr pay)
theorem margin_grid (p : Table) (h : MarginRows p) (pay : marginTotal p ≤ marginAllowance) :
  Grid exactMargin marginLimit :=
 Rat.le_trans (full_mono (fun g ↦ margin_upper g _ (h g))) ((margin_iff p).mpr pay)
end A156.G2.ClipBridge.Pop.Weights
end
end
section
noncomputable section
namespace A156.G2.ClipBridge.Pop.Weights
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open Candidate.Scheme.A156.ClipMass Candidate.Scheme.A156.ClipMean
def epsilon : Rat:=1 / 2^244
def delta : Rat:=1 / (Beyond.scale : Rat)
def roundUp (x : Rat) : Nat:=(x * (Beyond.scale : Rat)).ceil.toNat
theorem round_interval {x : Rat} (hx : 0 ≤ x) :
    x ≤ value (roundUp x)∧value (roundUp x) ≤ x + delta:=by
  let y:=x * (Beyond.scale : Rat)
  have hy : 0 ≤ y:=Rat.mul_nonneg hx Rat.natCast_nonneg
  have c : 0 ≤ y.ceil:=Rat.intCast_le_intCast.mp (Rat.le_trans hy Rat.le_ceil)
  have cast : (roundUp x : Rat)=(y.ceil : Rat):=by
    unfold roundUp
    rw [← Rat.intCast_natCast,Int.toNat_of_nonneg c]
  constructor
  · apply Rat.le_of_mul_le_mul_right _ scale_pos
    rw [value,unscale,cast]
    exact Rat.le_ceil
  · apply Rat.le_of_mul_le_mul_right _ scale_pos
    rw [value,unscale,cast,Rat.add_mul,delta,unscale]
    exact Rat.le_of_lt Rat.ceil_lt
theorem product_error {a b x y B d : Rat} (he : a ≤ b) (nn : 0 ≤ b) (hx : x ≤ B)
    (hy : y ≤ x + d) : b * y ≤ a*x + (b-a)*B + b*d:=by
  have h:=Rat.mul_le_mul_of_nonneg_left hy nn
  have k:=Rat.mul_le_mul_of_nonneg_left hx ((Rat.le_iff_sub_nonneg _ _).mp he)
  grind
theorem total_error (a b x y : Nat→ Rat) (B d : Rat) (n : Nat)
  (h : ∀ i,i < n→ a i ≤ b i∧0 ≤ b i∧x i ≤ B∧y i ≤ x i + d) :
  total (fun i ↦ b i * y i) n ≤ total (fun i ↦ a i * x i) n +
   (total b n - total a n)*B + total b n*d:=by
 induction n with
 | zero =>
  simp only [total,Rat.sub_self,Rat.zero_mul,Rat.add_zero]
  exact Rat.le_refl
 | succ n ih =>
  have step:=ih (fun i hi ↦ h i (by omega))
  obtain ⟨he,nn,hx,hy⟩:=h n (by omega)
  have t:=product_error he nn hx hy
  simp only [total]
  grind
theorem span_error (a b x y : Nat→ Rat) (B d : Rat) (l r : Nat)
  (h : ∀ i,l ≤ i→ i < r→ a i ≤ b i∧0 ≤ b i∧x i ≤ B∧y i ≤ x i + d) :
  spanSum (fun i ↦ b i * y i) l r ≤ spanSum (fun i ↦ a i * x i) l r +
   (spanSum b l r - spanSum a l r)*B + spanSum b l r*d :=
 total_error (fun i ↦ a (l+i)) (fun i ↦ b (l+i)) (fun i ↦ x (l+i)) (fun i ↦ y (l+i))
  B d (r-l) (fun i hi ↦ h (l+i) (by omega) (by omega))
theorem eps_nn : 0 ≤ epsilon:=by decide +kernel
theorem delta_nn : 0 ≤ delta:=by decide +kernel
theorem collect {v w x y B : Rat} (p : 1 ≤ B) (a : v - w ≤ epsilon) (b : v ≤ 2)
    (h : y ≤ x + (v-w)*B + v*delta) : y ≤ x + B * (2*epsilon):=by
  have pn : 0 ≤ B:=Rat.le_trans (by decide : (0:Rat) ≤ 1) p
  have u:=Rat.mul_le_mul_of_nonneg_right a pn
  have t:=Rat.mul_le_mul_of_nonneg_right b delta_nn
  have s : 2*delta ≤ epsilon:=by decide +kernel
  have r:=Rat.mul_le_mul_of_nonneg_left p eps_nn
  grind
theorem span_first (a : Nat→ Rat) :
  spanSum a 1 28=total a 28 - a 0:=by
 have h:=Candidate.Scheme.A156.ClipMass.split (by decide : 1 ≤ 28) a
 rw [show total a 1=a 0 by rw [total,total,Rat.zero_add]] at h
 exact (show ∀ u v w : Rat,u=v+w→ w=u-v by grind) _ _ _ h
theorem prefix_weights (g : Owner) :
   (spanSum (rate g) 1 28 + stop g) -
     (spanSum (mass B1.Y1 g) 1 28 + (1 - total (mass B1.Y1 g) 28)) ≤ epsilon ∧
     spanSum (rate g) 1 28 + stop g ≤ 2:=by
 have aux {u v x y t e : Rat} (a : 0 ≤ x) (b : x ≤ y) (c : t + v=1 + e) (k : e ≤ 1) :
     (v-y+t) - (u-x+(1-u)) ≤ e∧v-y+t ≤ 2:=by grind
 rw [span_first,span_first]
 exact aux (nn_mass g 0) (mass_le g 0 (by decide)) (reserve g) (by decide +kernel)
theorem combine_errors {a b c d p q r s B : Rat}
    (h : p ≤ q + (a-b)*B + a*delta) (k : r ≤ s + (c-d)*B + c*delta) :
    p + r ≤ (q+s) + (a+c-(b+d))*B + (a+c)*delta:=by grind
theorem clip_accuracy (g : Owner) (f u : Nat→ Rat) (B : Rat) (p : 1 ≤ B)
   (bound : ∀ q,1 ≤ q→ q ≤ 28→ f q ≤ B)
   (approx : ∀ q,1 ≤ q→ q ≤ 28→ u q ≤ f q + delta) :
   clip g u ≤ row (mass B1.Y1 g) f + B*(2*epsilon):=by
 have head:=span_error (mass B1.Y1 g) (rate g) f u B delta 1 28
   (fun q a c ↦ ⟨mass_le g q (Nat.le_trans (Nat.le_of_lt c) (by decide)), rate_nn g q,
     bound q a (Nat.le_of_lt c),approx q a (Nat.le_of_lt c)⟩)
 have edge:=product_error (residual_upper g) (stop_nonneg g)
   (bound 28 (by decide) (by decide)) (approx 28 (by decide) (by decide))
 exact collect p (prefix_weights g).1 (prefix_weights g).2 (combine_errors head edge)
theorem sum_mono (a b : Nat→ Rat) (n : Nat) (h : ∀ i,i < n→ a i ≤ b i) :
  total a n ≤ total b n:=by
 induction n with
 | zero=>exact Rat.le_refl
 | succ n ih =>
  rw [total,total]
  exact rat_add_le_add (ih (fun i hi ↦ h i (by omega))) (h n (by omega))
theorem tail_weights (g : Owner) :
   spanSum (rate g) 29 128 - spanSum (mass B1.Y1 g) 29 128 ≤ epsilon ∧
     spanSum (rate g) 29 128 ≤ 2:=by
 have rest (f : Nat→ Rat):=Candidate.Scheme.A156.ClipMass.split (by decide : 29 ≤ 128) f
 have p:=sum_mono (mass B1.Y1 g) (rate g) 29
   (fun i h ↦ mass_le g i (Nat.le_trans (Nat.le_of_lt h) (by decide)))
 have q:=sum_mono (fun _ ↦ 0) (rate g) 29 (fun i _ ↦ rate_nn g i)
 rw [vanishes (fun _ _ ↦ rfl)] at q
 have aux {u v x y s t e : Rat} (a : u=x+s) (b : v=y+t)
     (c : x ≤ y) (d : 0 ≤ y) (f : v - u ≤ e) (k : v ≤ 2) : t-s ≤ e∧t ≤ 2:=by grind
 exact aux (rest _) (rest _) p q (prefix_gap g 128 (Nat.le_refl _))
   (Rat.le_trans (total_upper g) (by decide +kernel))
theorem tail_accuracy (g : Owner) (f u : Nat→ Rat)
   (bound : ∀ q,29 ≤ q→ q < 128→ f q ≤ 1)
   (approx : ∀ q,29 ≤ q→ q < 128→ u q ≤ f q + delta) :
   tail g u ≤ spanSum (fun q ↦ mass B1.Y1 g q * f q) 29 128 + 1*(2*epsilon):=by
 have head:=span_error (mass B1.Y1 g) (rate g) f u 1 delta 29 128
   (fun q a c ↦ ⟨mass_le g q (Nat.le_trans (Nat.le_of_lt c) (by decide)), rate_nn g q,
     bound q a c,approx q a c⟩)
 exact collect Rat.le_refl (tail_weights g).1 (tail_weights g).2 head
end A156.G2.ClipBridge.Pop.Weights
end
end

