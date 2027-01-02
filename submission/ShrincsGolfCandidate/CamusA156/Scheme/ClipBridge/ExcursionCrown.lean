-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.ClipBridge.Weights
import ShrincsGolfCandidate.CamusText.MathBlocks
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.OwnerRanks
set_option autoImplicit false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 5000000
set_option maxRecDepth 7200
section
section
namespace A156.G2.ClipBridge.Pop.Excursion
noncomputable section
open scoped Classical
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open A156.G2.ClipBridge.Pop.Weights
open Candidate.Scheme.A156.ClipMass
open A156.G2.ClipBridge.Pop
open A156.Partition A156.Geometry A156.Chronology
structure Step where
 time : Nat
 site : Option Nat
 bit : Fin 2
variable {p : Position} {i j : Nat} {P Q : Path p→ Prop} {r s : Rat} {b : Fin 2}
structure Record (j : Nat) (P : Path p→ Prop) (r : Rat) : Prop where
 known : Seen (38-j) P
 limit : (traces p).prob P ≤ r
theorem Record.relax (h : Record j P r) (u : j ≤ i) : Record i P r :=
 ⟨h.known.more (by omega),h.limit⟩
theorem Record.transfer (h : Record j P r) (e : ∀ x,P x ↔ Q x) : Record j Q r:=by
 have f : P=Q:=funext fun x=>propext (e x)
 exact f ▸ h
theorem Record.location (h : Record j P r) (a : j ≤ i) (v : i < 38) (y : Nat) :
   Record i (fun x=>P x∧atSite i y x) (r * hitFee (i-j)):=by
 exact ⟨(h.relax a).known.and (seen_site p (by omega) y),
   Rat.le_trans (next_site (by omega) a h.known y)
     (Rat.mul_le_mul_of_nonneg_right h.limit (Rat.le_of_lt (hitFee_pos _)))⟩
theorem Record.branch (h : Record i P r) (v : i < 38) (b : Fin 2) :
  Record (i+1) (fun x=>P x∧atBit i b x) (r * unit 2):=by
 refine ⟨?_,Rat.le_trans (next_bit v h.known b)
  (Rat.mul_le_mul_of_nonneg_right h.limit (Rat.le_of_lt (unit_pos (by decide))))⟩
 rw [show 38-(i+1)=37-i by omega]
 exact (h.known.more (by omega)).and (seen_bit p v b)
def Step.satisfied (s : Step) (h : Mark) : Prop :=
 (∀ y,s.site=some y→ h.site s.time=y)∧h.path s.time=s.bit
def Step.price (s : Step) (j : Nat) : Rat :=
 match s.site with
 | none=>unit 2
 | some _=>hitFee (s.time-j) * unit 2
theorem Record.next (h : Record j P r) {u : Step} (a : j ≤ u.time) (v : u.time < 38) :
    Record (u.time+1) (fun x=>P x∧u.satisfied (cursor x)) (r*u.price j):=by
  rcases u with ⟨t,_|y,z⟩
  · apply ((h.relax a).branch v z).transfer
    intro x
    simp only [Step.satisfied,atBit,reduceCtorEq,false_implies,implies_true,true_and]
  · simp only [Step.price,← Rat.mul_assoc]
    apply ((h.location a v y).branch v z).transfer
    intro x
    simp [Step.satisfied,atBit,atSite,and_assoc]
end
end A156.G2.ClipBridge.Pop.Excursion
end
section
namespace A156.G2.ClipBridge.Pop.Excursion
noncomputable section
open scoped Classical
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open A156.G2.ClipBridge.Pop.Weights
open Candidate.Scheme.A156.ClipMass
open A156.G2.ClipBridge.Pop
open A156.Partition A156.Geometry A156.Chronology
variable {p : Position} {j : Nat} {P : Path p→ Prop} {r : Rat} {l : List Step}
def legal (j : Nat) : List Step→ Prop
 | []=>True
 | a::t=>j ≤ a.time∧a.time < 38∧legal (a.time+1) t
def fee (j : Nat) : List Step→ Rat
 | []=>1
 | a::t=>a.price j * fee (a.time+1) t
def holds (l : List Step) (h : Mark) := ∀ a ∈ l,Step.satisfied a h
theorem holds_cons (a : Step) (t : List Step) (h : Mark) :
  holds (a::t) h ↔ a.satisfied h∧holds t h:=by
 simp [holds]
theorem fee_pos (l : List Step) (j : Nat) : 0 < fee j l:=by
 induction l generalizing j with
 | nil=>rw [fee]; decide
 | cons a t ih =>
   apply Rat.mul_pos _ (ih (a.time+1))
   unfold Step.price
   split
   · exact unit_pos (by decide)
   · exact Rat.mul_pos (hitFee_pos _) (unit_pos (by decide))
theorem Record.extend (h : Record j P r) (a : legal j l) :
  (traces p).prob (fun x=>P x∧holds l (cursor x)) ≤ r * fee j l:=by
 induction l generalizing j P r with
 | nil =>
  have z : (fun x=>P x∧holds [] (cursor x))=P:=by
   funext x
   simp [holds]
  rw [z,fee,Rat.mul_one]
  exact h.limit
 | cons u t ih =>
  obtain ⟨k,v,s⟩:=a
  have y:=ih (h.next (u:=u) k v) s
  simp only [fee,holds_cons,← and_assoc,← Rat.mul_assoc]
  exact y
def raw (a : Nat) (x : Path p):=start (cursor x)=a
theorem raw_record (p : Position) (a : Nat) :
   Record 0 (p:=p) (raw a) (unit (owners p*64)):=by
 have e (x : Path p) : raw a x ↔ (ordinal x).val / 2^38=a:=by
   rw [raw,start_raw]
 exact ⟨⟨_,known_check 38 (· = a),e⟩,
   prefix_mass (Nat.mul_pos (ownPos p) (by decide : 0 < 64))
     (prefix_cap p (d:=6) (by decide)) a e⟩
theorem raw_sequence (p : Position) (a : Nat) (b : legal 0 l) :
  (traces p).prob (fun x=>raw a x∧holds l (cursor x)) ≤
   unit (owners p*64) * fee 0 l :=
 (raw_record p a).extend b
end
end A156.G2.ClipBridge.Pop.Excursion
end
section
namespace A156.G2.ClipBridge.Pop.Excursion
noncomputable section
open scoped Classical
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open A156.G2.ClipBridge.Pop.Weights
open Candidate.Scheme.A156.ClipMass
open A156.G2.ClipBridge.Pop
open A156.Partition A156.Geometry A156.Chronology
variable {p : Position} {i d y : Nat} {b : Fin 2} {t : Mark} {l : List Step}
def contact (i y : Nat) (b : Fin 2) : Step:=⟨i,some y,b⟩
def sideFee (i : Nat) (l : List Step):=unit 2048 * unit 2 * fee (i+1) l
theorem contact_iff (x : Path p) :
  holds (contact i y b::l) (cursor x) ↔
   (atSite i y x∧atBit i b x)∧holds l (cursor x):=by
 simp [holds_cons,Step.satisfied,contact,atSite,atBit]
theorem side_sequence (p : Position) (h : t.owner < owners p) (v : i < 38)
  (r : Opposite y (t.site i)) (b : Fin 2) (a : legal (i+1) l) :
  (traces p).prob (fun x=>holds (contact i y b::l) (cursor x)) ≤ sideFee i l:=by
 have z : Record i (p:=p) (atSite i y) (unit 2048) :=
  ⟨seen_site p (by omega) y,outer p h (by omega) r⟩
 simp only [contact_iff]
 exact (z.branch v b).extend a
theorem prefix_sequence (p : Position) (hd : d ≤ 6) (v : i < 38)
   (r : Opposite y (t.site i)) (b : Fin 2) (a : legal (i+1) l) :
   (traces p).prob (fun x=>rootEvent t d x ∧
     holds (contact i y b::l) (cursor x)) ≤
       unit (owners p * 2^d) * sideFee i l:=by
 have z : Record i (p:=p) (fun x=>rootEvent t d x∧atSite i y x)
     (unit (owners p * 2^d) * unit 2048) :=
   ⟨((known_root p t hd).more (by omega)).and (seen_site p (by omega) y),
     coupon p hd (by omega) r⟩
 simp only [contact_iff,← and_assoc,sideFee,← Rat.mul_assoc]
 exact (z.branch v b).extend a
theorem no_first (v : i ≤ 4+d) (a : d ≤ 6) (r : Opposite y (t.site i))
  {h : Mark} (f : shared d h t) (s : holds (contact i y b::l) h) : False:=by
 have b0:=((holds_cons _ _ _).mp s).1.1 y rfl
 change h.site i=y at b0
 exact early f.1 a f.2 v (by rwa [b0])
end
end A156.G2.ClipBridge.Pop.Excursion
end
section
namespace A156.G2.ClipBridge.Pop.Excursion
noncomputable section
open scoped Classical
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open A156.G2.ClipBridge.Pop.Weights
open Candidate.Scheme.A156.ClipMass
open A156.G2.ClipBridge.Pop
open A156.Partition A156.Geometry A156.Chronology
inductive Opening
 | free
 | startAt (address : Nat)
 | first (i y : Nat) (bit : Fin 2) (depth : Option Nat)
structure Bill where
 first : Opening
 rest : List Step
def condition (h t : Mark) : Option Nat→ Prop
 | none=>True
 | some d=>shared d h t
def fits (h t : Mark) (a : Bill) : Prop :=
 match a.first with
 | .free=>True
 | .startAt s=>start h=s∧holds a.rest h
 | .first i y b d=>condition h t d∧holds (contact i y b::a.rest) h
def feeRoot (p : Position) : Option Nat→ Rat
 | none=>1
 | some d=>unit (owners p * 2^d)
def cost (p : Position) (a : Bill) : Rat :=
 match a.first with
 | .free=>1
 | .startAt _=>unit (owners p*64) * fee 0 a.rest
 | .first i _ _ d=>feeRoot p d * sideFee i a.rest
def valid (t : Mark) (a : Bill) : Prop :=
 match a.first with
 | .free=>a.rest=[]
 | .startAt _=>legal 0 a.rest
 | .first i y _ d=>i < 38∧Opposite y (t.site i) ∧
   (∀ r,d=some r→ r ≤ 6)∧legal (i+1) a.rest
variable {p : Position} {t : Mark} {a : Bill}
theorem fits_cursor (x : Path p) (w : Ink) (t : Mark) (a : Bill) :
  fits (write p x w) t a ↔ fits (cursor x) t a:=by
 obtain ⟨o,l,s,b⟩:=same_route x w
 rcases a with ⟨_|j|⟨_,_,_,_|d⟩,r⟩ <;>
  simp only [fits,condition,start,shared,holds,Step.satisfied,o,l,s,b]
theorem bill (h : t.owner < owners p) (v : valid t a) :
   (traces p).prob (fun x=>fits (cursor x) t a) ≤ cost p a:=by
 rcases a with ⟨_|s|⟨i,y,b,_|d⟩,r⟩
 · simp [Mean.prob,fits,ind,Mean.const,cost]
 · exact raw_sequence p s v
 · obtain ⟨w,g,_,u⟩:=v
   simp only [fits,condition,true_and,cost,feeRoot,Rat.one_mul]
   exact side_sequence p h w g b u
 · obtain ⟨w,g,m,u⟩:=v
   exact prefix_sequence p (m d rfl) w g b u
end
end A156.G2.ClipBridge.Pop.Excursion
end
section
namespace A156.G2.ClipBridge.Pop.Excursion
noncomputable section
open scoped Classical
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open A156.G2.ClipBridge.Pop.Weights
open Candidate.Scheme.A156.ClipMass
open A156.G2.ClipBridge.Pop
open A156.Partition A156.Geometry A156.Chronology
variable {p : Position} {n q : Nat} {A : Type} {t : Mark}
def product : (n : Nat)→ (Fin n→ Rat)→ Rat
 | 0,_=>1
 | n+1,f=>f 0 * product n (fun j=>f j.succ)
def total (p : Position) (m : Fin q→ Bill):=product q (fun j=>cost p (m j))
theorem product_nonneg (n : Nat) (f : Fin n→ Rat) (h : ∀ j,0 ≤ f j) :
  0 ≤ product n f:=by
 induction n with
 | zero=>rw [product]; decide
 | succ n ih=>exact Rat.mul_nonneg (h 0) (ih _ (fun j=>h j.succ))
theorem each (μ : Mean A) (q : Nat) (P : Fin q→ A→ Prop) :
  (μ.iid q).prob (fun x => ∀ i,P i (x i))=product q (fun i => μ.prob (P i)):=by
 induction q with
 | zero =>
  rw [product]
  have e : (fun x : Fin 0→ A => ∀ i,P i (x i))=fun _=>True:=by
   funext x
   exact propext ⟨fun _=>trivial,fun _ i=>Fin.elim0 i⟩
  rw [e,Mean.prob]
  simp [ind,Mean.const]
 | succ q ih =>
  rw [product,← ih (fun i=>P i.succ)]
  simp only [Mean.iid,Mean.bind,Mean.point,Mean.prob,Fin.forall_fin_succ,
   Fin.cases_zero,Fin.cases_succ,ind_and,Mean.scale,Mean.right]
theorem product_le (n : Nat) (f g : Fin n→ Rat) (h : ∀ i,0 ≤ f i)
  (u : ∀ i,f i ≤ g i) : product n f ≤ product n g:=by
 induction n with
 | zero=>exact Rat.le_refl
 | succ n ih =>
  rw [product,product]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (u 0)
   (product_nonneg _ _ fun j=>h j.succ))
   (Rat.mul_le_mul_of_nonneg_left (ih _ _ (fun j=>h j.succ) (fun j=>u j.succ))
    (Rat.le_trans (h 0) (u 0)))
def routed (x : Fin q→ Path p) (t : Mark) (m : Fin q→ Bill) :=
 ∀ j,fits (cursor (x j)) t (m j)
theorem population (h : t.owner < owners p) (m : Fin q→ Bill) (v : ∀ i,valid t (m i)) :
  ((traces p).iid q).prob (fun x=>routed x t m) ≤ total p m:=by
 unfold routed
 rw [each (traces p) q (fun i x=>fits (cursor x) t (m i))]
 exact product_le q _ _ (fun _=>(traces p).nonneg _) (fun i=>bill h (v i))
end
end A156.G2.ClipBridge.Pop.Excursion
end
section
namespace A156.G2.ClipBridge.Pop.Excursion
noncomputable section
open scoped Classical
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open A156.G2.ClipBridge.Pop.Weights
open Candidate.Scheme.A156.ClipMass
open A156.G2.ClipBridge.Pop
open A156.Partition A156.Geometry A156.Chronology
variable {p : Position} {n q : Nat} {A B : Type} {t : Mark} {r : Rat}
theorem charge_on (a : Mean A) (P : A→ Prop) (f : A→ Rat)
   (u : ∀ i,P i→ f i ≤ r) (v : ∀ i,¬P i→ f i=0) :
   a.run f ≤ a.prob P*r:=by
 rw [Mean.prob,← Mean.right]
 apply a.mono
 intro i
 by_cases h : P i
 · rw [ind,if_pos h,Rat.one_mul]
   exact u i h
 · rw [ind,if_neg h,Rat.zero_mul,v i h]
   exact Rat.le_refl
theorem hit (p : Position) (y : Target) (P : Tape q→ Prop) :
  ((law frozenBooks y p).iid q).prob P =
  ((traces p).iid q).run fun x =>
   (paints.iid q).prob fun w=>P (applyAt (write p) x w):=by
 rw [law_split]
 exact batch _ _ flip_paints (write p) _ (fun z=>ind (P z))
theorem bounded (y : Target) (h : t.owner < owners p) (m : Fin q→ Bill)
  (v : ∀ i,valid t (m i)) (P : Tape q→ Prop)
  (support : ∀ H,P H→ ∀ i,fits (H i) t (m i))
  (z : 0 ≤ r) (price : ∀ x : Fin q→ Path p,routed x t m→
   (paints.iid q).prob (fun w=>P (applyAt (write p) x w)) ≤ r) :
  ((law frozenBooks y p).iid q).prob P ≤ total p m*r:=by
 rw [hit]
 refine Rat.le_trans (charge_on _ (fun x=>routed x t m) _ price ?_)
  (Rat.mul_le_mul_of_nonneg_right (population h m v) z)
 intro x f
 apply Mean.empty
 intro w a
 exact f (fun j=>(fits_cursor (x j) (w j) t (m j)).mp (support _ a j))
theorem applied (y : Target) (h : t.owner < owners p) (m : Fin q→ Bill)
  (v : ∀ i,valid t (m i)) :
  ((law frozenBooks y p).iid q).prob (fun H => ∀ i,fits (H i) t (m i)) ≤ total p m:=by
 rw [← Rat.mul_one (total p m)]
 refine bounded y h m v _ (fun _ e=>e) (by decide) ?_
 intro x _
 apply Mean.upper
 intro z
 unfold ind
 split <;> decide
end
end A156.G2.ClipBridge.Pop.Excursion
end
section
namespace A156.G2.ClipBridge.Pop.Excursion
noncomputable section
open scoped Classical
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open A156.G2.ClipBridge.Pop.Weights
open Candidate.Scheme.A156.ClipMass
open A156.G2.ClipBridge.Pop
open A156.Partition A156.Geometry A156.Chronology
theorem result :
  (∀ (p : Position) (y : Target) (t : Mark),t.owner < owners p→
   ∀ q (m : Fin q→ Bill),(∀ j,valid t (m j))→
    ((law frozenBooks y p).iid q).prob (fun H => ∀ j,fits (H j) t (m j)) ≤ total p m) ∧
  (∀ (g : Owner) (q : Nat),localMean g q =
   ((traces (rep g)).iid (q+1)).run fun x =>
    (paints.iid (q+1)).prob fun w=>approves (applyAt (write (rep g)) x w)) ∧
  (∀ q (H : Tape q) (t : Mark) (i : Nat),
   RingD H t i ↔ leave H t i∨(¬leave H t i∧wins H t i) ∨
    (¬leave H t i ∧ ¬wins H t i ∧ ∃ j,outside (H j) t i)) ∧
  (∀ (p : Position) (t : Mark) (i y d : Nat),d ≤ 6→ i ≤ 38→ Opposite y (t.site i)→
   (traces p).prob (fun x=>rootEvent t d x∧atSite i y x) ≤
    unit (owners p * 2^d) * unit 2048) :=
 ⟨fun _ y _ h _ m=>applied y h m,all_marks,fun _ _ _ _=>ring,
  fun p _ _ _ _=>coupon p⟩
end
end A156.G2.ClipBridge.Pop.Excursion
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Crown
noncomputable section
open scoped Classical
open A156.Tail
open A156.C4 (ratSum)
open A156.Sampling
def lexWords : List Nat→ Nat→ List (List Nat)
 | [],s=>if s=0 then [[]] else []
 | c :: cs,s=>(List.range (min c s + 1)).flatMap fun j =>
     (lexWords cs (s - j)).map (j :: ·)
def guardWord (w : List Nat) : Nat:=(w.getD 1 0 + w.getD 3 0 + w.getD 5 0) % 2
def guardSuff (pos : Nat) : List Nat→ Nat
 | []=>0
 | d :: ds=>((if pos % 2=1 then d else 0) + guardSuff (pos + 1) ds) % 2
theorem guardSuff_zero_len6 (w : List Nat) (h : w.length=6) :
  guardSuff 0 w=guardWord w:=by
 rcases w with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,
  _ | ⟨e,_ | ⟨f,_ | _⟩⟩⟩⟩⟩⟩ <;> simp at h
 simp only [guardSuff,guardWord,List.getD_eq_getElem?_getD,List.getElem?_cons_zero,
  List.getElem?_cons_succ,Option.getD_some,Nat.zero_add]
 have h0 : ¬ (0 : Nat) % 2=1:=by decide
 simp only [if_neg h0,if_true]
 omega
def rootCap : Nat → Nat
 | 0 => 5
 | 1 => 7
 | 2 => 8
 | _ => 9
theorem rootCap_bounds (k : Nat) : 5 ≤ rootCap k ∧ rootCap k ≤ 9 := by
 match k with
 | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => simp [rootCap]
def rootCaps : Nat → Nat → List Nat
 | _, 0 => []
 | pos, rem+1 => rootCap pos :: rootCaps (pos+1) rem
def rootSuff (pos rem s par : Nat) : List (List Nat) :=
 (lexWords (rootCaps pos rem) s).filter (fun w=>guardSuff pos w == par % 2)
def rootFullList (g : Nat) : List (List Nat) :=
 (lexWords [5,7,8,9,9,9] 15).filter (fun w=>guardWord w == g % 2)
def rootCountSpec (pos : Nat) : Nat→ Nat→ Nat→ Nat
 | 0,s,par=>if s=0∧par % 2=0 then 1 else 0
 | rem + 1,s,par =>
   ((List.range (min (rootCap pos) s + 1)).map fun j =>
    rootCountSpec (pos + 1) rem (s - j) ((par + if pos % 2=1 then j else 0) % 2)).sum
def dpCell (tbl : List (Nat × Nat)) (s par : Nat) : Nat :=
 let cell:=tbl.getD s (0,0)
 if par % 2=0 then cell.1 else cell.2
def rootTable : Nat→ Nat→ List (Nat × Nat)
 | _,0=>(1,0) :: List.replicate 17 (0,0)
 | pos,rem + 1 =>
     let prev:=rootTable (pos + 1) rem
     (List.range 18).map fun s =>
       let cnt := fun par =>
         ((List.range (min (rootCap pos) s + 1)).map fun j =>
           dpCell prev (s - j) ((par + if pos % 2=1 then j else 0) % 2)).sum
       (cnt 0,cnt 1)
def rootCount (pos rem s par : Nat) : Nat :=
 dpCell (rootTable pos rem) s par
theorem rootCount_eq_spec (pos rem s par : Nat) (hs : s ≤ 17) :
   rootCount pos rem s par=rootCountSpec pos rem s par:=by
 induction rem generalizing pos s par with
 | zero =>
   unfold rootCount rootCountSpec dpCell rootTable
   cases s with
   | zero =>
     simp only [List.getD_eq_getElem?_getD,List.getElem?_cons_zero,Option.getD_some,
       true_and]
   | succ s' =>
     have hs' : s' < 17 := by omega
     simp only [List.getD_eq_getElem?_getD,List.getElem?_cons_succ,
       List.getElem?_replicate,if_pos hs',Option.getD_some,
       show ¬ (s' + 1 = 0 ∧ par % 2 = 0) by omega, if_false]
     split <;> rfl
 | succ rem ih =>
   unfold rootCount rootCountSpec dpCell
   simp only [rootTable,List.getD_eq_getElem?_getD,List.getElem?_map,
     List.getElem?_range (by omega : s < 18),Option.map_some,Option.getD_some]
   by_cases hp : par % 2=0
   · rw [if_pos hp]
     congr 1
     apply List.map_congr_left
     intro j hj
     have hje : s - j ≤ 17:=by omega
     have hmod : (par + if pos % 2=1 then j else 0) % 2 =
         (0 + if pos % 2=1 then j else 0) % 2:=by omega
     rw [hmod]
     exact ih (pos + 1) (s - j) _ hje
   · rw [if_neg hp]
     congr 1
     apply List.map_congr_left
     intro j hj
     have hje : s - j ≤ 17:=by omega
     have hmod : (par + if pos % 2=1 then j else 0) % 2 =
         (1 + if pos % 2=1 then j else 0) % 2:=by omega
     rw [hmod]
     exact ih (pos + 1) (s - j) _ hje
theorem root_class_sizes :
  rootCount 0 6 15 0=5745∧rootCount 0 6 15 1=5754:=by
 decide +kernel
def pickDigit (cnt : Nat→ Nat) : Nat→ Nat→ Nat→ Nat × Nat
 | 0,d,r=>(d,r)
 | fuel + 1,d,r =>
   let c:=cnt d
   if r < c then (d,r) else pickDigit cnt fuel (d + 1) (r - c)
def unrankRootFull (pos : Nat) : Nat→ Nat→ Nat→ Nat→ List Nat
 | 0,_,_,_=>[]
 | rem + 1,s,par,rank =>
     let cap:=min (rootCap pos) s
     let cnt := fun j =>
       rootCount (pos + 1) rem (s - j) ((par + if pos % 2=1 then j else 0) % 2)
     let (j,remRank):=pickDigit cnt cap 0 rank
     j :: unrankRootFull (pos + 1) rem (s - j)
       ((par + if pos % 2=1 then j else 0) % 2) remRank
def rootWord (g r : Nat) : List Nat :=
 let g' := g % 2
 let n:=rootCount 0 6 15 g'
 unrankRootFull 0 6 15 g' (slotRank n r)
theorem mem_lexWords {cs : List Nat} {s : Nat} {w : List Nat} (hw : w ∈ lexWords cs s) :
    w.length=cs.length∧w.sum=s ∧
    ∀ k (hk : k < w.length),w[k] ≤ cs.getD k 0:=by
  induction cs generalizing s w with
  | nil =>
    unfold lexWords at hw
    split at hw
    · rename_i hs
      simp only [List.mem_singleton] at hw
      subst hw
      exact ⟨rfl,hs.symm,fun k hk=>by simp at hk⟩
    · simp at hw
  | cons c cs ih =>
    simp only [lexWords,List.mem_flatMap,List.mem_range,List.mem_map] at hw
    rcases hw with ⟨j,hj,ws,hws,rfl⟩
    obtain ⟨hlen,hsum,hbound⟩:=ih hws
    refine ⟨by simp [hlen],by simp [hsum]; omega,?_⟩
    intro k hk
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero,List.getD_eq_getElem?_getD,List.getElem?_cons_zero,
        Option.getD_some]
      omega
    | succ k' =>
      simp only [List.getElem_cons_succ,List.getD_eq_getElem?_getD,List.getElem?_cons_succ]
      exact hbound k' (by simp at hk; omega)
private theorem guardSuff_cons_eq (pos j par : Nat) (ws : List Nat) :
   (guardSuff pos (j :: ws) == par % 2) =
   (guardSuff (pos + 1) ws == (par + if pos % 2=1 then j else 0) % 2):=by
 have hlt : guardSuff (pos + 1) ws < 2:=by
   cases ws with
   | nil=>simp [guardSuff]
   | cons _ _=>simp only [guardSuff]; exact Nat.mod_lt _ (by decide)
 simp only [guardSuff]
 cases hb : (guardSuff (pos + 1) ws == (par + if pos % 2=1 then j else 0) % 2)
 · simp only [beq_eq_false_iff_ne] at hb ⊢
   omega
 · simp only [beq_iff_eq] at hb ⊢
   omega
private theorem rootSuff_succ (pos rem s par : Nat) :
   rootSuff pos (rem + 1) s par =
     (List.range (min (rootCap pos) s + 1)).flatMap fun j =>
       (rootSuff (pos + 1) rem (s - j) ((par + if pos % 2=1 then j else 0) % 2)).map (j :: ·):=by
 unfold rootSuff
 simp only [rootCaps,lexWords,List.filter_flatMap,List.filter_map]
 congr 1
 funext j
 congr 1
 apply List.filter_congr
 intro ws _
 simpa [Function.comp] using guardSuff_cons_eq pos j par ws
theorem rootSuff_length (pos rem s par : Nat) :
   (rootSuff pos rem s par).length=rootCountSpec pos rem s par:=by
 induction rem generalizing pos s par with
 | zero =>
   unfold rootSuff rootCaps rootCountSpec lexWords
   by_cases hs : s=0
   · subst hs
     simp only [rootCaps,ite_true,List.filter_cons,List.filter_nil,guardSuff]
     by_cases hp : par % 2=0
     · simp [hp]
     · have hne : (0 == par % 2)=false:=beq_false_of_ne (Ne.symm hp)
       simp [hp,hne]
   · simp [hs]
 | succ rem ih =>
   rw [rootSuff_succ,rootCountSpec,List.length_flatMap]
   congr 1
   apply List.map_congr_left
   intro j _
   rw [List.length_map,ih]
theorem rootSuff_length_eq_count (pos rem s par : Nat) (hs : s ≤ 17) :
  (rootSuff pos rem s par).length=rootCount pos rem s par:=by
 rw [rootSuff_length,rootCount_eq_spec pos rem s par hs]
theorem rootFullList_eq_rootSuff (g : Nat) : rootFullList g=rootSuff 0 6 15 g:=by
 unfold rootFullList rootSuff
 change (lexWords (rootCaps 0 6) 15).filter (fun w=>guardWord w == g % 2) =
  (lexWords (rootCaps 0 6) 15).filter (fun w=>guardSuff 0 w == g % 2)
 apply List.filter_congr
 intro w hw
 have hlen : w.length=6:=(mem_lexWords hw).1
 rw [guardSuff_zero_len6 w hlen]
theorem rootFullList_length (g : Nat) :
  (rootFullList g).length=rootCount 0 6 15 (g % 2):=by
 rw [rootFullList_eq_rootSuff,rootSuff_length_eq_count 0 6 15 g (by decide)]
 unfold rootCount dpCell
 rw [Nat.mod_mod]
private theorem flatMap_range'_getElem? {α : Type} (f : Nat→ List α)
    (n start r : Nat) (hr : r < ((List.range' start n).map (fun j => (f j).length)).sum) :
    let (j,rem):=pickDigit (fun k=>(f k).length) (n - 1) start r
    ((List.range' start n).flatMap f)[r]? = (f j)[rem]? ∧
    start ≤ j∧j < start + n∧rem < (f j).length:=by
  induction n generalizing start r with
  | zero=>simp at hr
  | succ n ih =>
    rw [List.range'_succ,List.flatMap_cons]
    cases n with
    | zero =>
      simp only [List.range'_succ,List.range'_zero,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,Nat.add_zero] at hr
      simp only [Nat.add_sub_cancel,pickDigit,List.range'_zero,List.flatMap_nil,
        List.append_nil]
      exact ⟨trivial,Nat.le_refl _,by omega,hr⟩
    | succ n' =>
      simp only [Nat.add_sub_cancel,pickDigit]
      simp only [List.range'_succ,List.map_cons,List.sum_cons] at hr
      by_cases hlt : r < (f start).length
      · rw [if_pos hlt]
        refine ⟨by rw [List.getElem?_append_left hlt],Nat.le_refl _,by omega,hlt⟩
      · rw [if_neg hlt]
        have hr' : r - (f start).length <
            ((List.range' (start + 1) (n' + 1)).map (fun j => (f j).length)).sum := by
          simp only [List.range'_succ,List.map_cons,List.sum_cons] at hr ⊢
          omega
        have step:=ih (start + 1) (r - (f start).length) hr'
        have hge : (f start).length ≤ r:=Nat.le_of_not_lt hlt
        simp only [Nat.add_sub_cancel] at step
        rw [List.getElem?_append_right hge]
        exact ⟨step.1,by omega,by omega,step.2.2.2⟩
theorem unrankRootFull_eq_getElem? (pos rem s par r : Nat) (hs : s ≤ 17)
   (hr : r < rootCount pos rem s par) :
   (rootSuff pos rem s par)[r]? = some (unrankRootFull pos rem s par r):=by
 induction rem generalizing pos s par r with
 | zero =>
   rw [rootCount_eq_spec pos 0 s par hs] at hr
   unfold rootCountSpec at hr
   split at hr
   · rename_i hsp
     obtain ⟨rfl,hp⟩:=hsp
     have hr0 : r=0:=by omega
     subst hr0
     unfold rootSuff rootCaps unrankRootFull lexWords
     simp [guardSuff,hp]
   · omega
 | succ rem ih =>
   rw [rootSuff_succ]
   have hsum : r < ((List.range' 0 (min (rootCap pos) s + 1)).map fun j =>
       ((rootSuff (pos + 1) rem (s - j)
         ((par + if pos % 2=1 then j else 0) % 2)).map (j :: ·)).length).sum:=by
     rw [← List.range_eq_range']
     have hlen:=rootSuff_length_eq_count pos (rem + 1) s par hs
     rw [rootSuff_succ,List.length_flatMap] at hlen
     omega
   have hstep:=flatMap_range'_getElem?
     (fun j=>(rootSuff (pos + 1) rem (s - j)
       ((par + if pos % 2=1 then j else 0) % 2)).map (j :: ·))
     (min (rootCap pos) s + 1) 0 r hsum
   have hcntEq :
       (fun k=>((rootSuff (pos + 1) rem (s - k)
         ((par + if pos % 2=1 then k else 0) % 2)).map (k :: ·)).length) =
       (fun k=>rootCount (pos + 1) rem (s - k)
         ((par + if pos % 2=1 then k else 0) % 2)):=by
     funext k
     rw [List.length_map,rootSuff_length_eq_count (pos + 1) rem (s - k) _ (by omega)]
   rw [← List.range_eq_range',Nat.add_sub_cancel] at hstep
   rw [hcntEq] at hstep
   rcases hstep with ⟨hget,_,_,hremLt⟩
   rw [List.length_map,rootSuff_length_eq_count (pos + 1) rem (s - _) _ (by omega)] at hremLt
   unfold unrankRootFull
   dsimp only at hget hremLt ⊢
   rw [hget,List.getElem?_map,ih (pos + 1) (s - _) _ _ (by omega) hremLt]
   rfl
theorem rootWord_eq_getElem? (g : Nat) (r : Fin 3264) :
   (rootFullList g)[slotRank (rootFullList g).length r.val]? = some (rootWord g r.val):=by
 rw [rootFullList_length,rootFullList_eq_rootSuff]
 have hn : 3264 ≤ rootCount 0 6 15 (g % 2):=by
   rcases Nat.mod_two_eq_zero_or_one g with h | h <;> rw [h]
   · rw [root_class_sizes.1]; decide
   · rw [root_class_sizes.2]; decide
 have hlt := (slotRank_spec hn r.isLt).1
 have hmod : rootSuff 0 6 15 g=rootSuff 0 6 15 (g % 2):=by
   unfold rootSuff
   simp
 rw [hmod]
 exact unrankRootFull_eq_getElem? 0 6 15 (g % 2) _ (by decide) hlt
theorem rootWord_eq_getD (g : Nat) (r : Fin 3264) :
  rootWord g r.val=(rootFullList g).getD (slotRank (rootFullList g).length r.val) []:=by
 rw [List.getD_eq_getElem?_getD,rootWord_eq_getElem? g r]
 rfl
theorem rootWord_mem (g : Nat) (r : Fin 3264) : rootWord g r.val ∈ rootFullList g :=
 List.mem_of_getElem? (rootWord_eq_getElem? g r)
theorem rootWord_spec (g : Nat) (r : Fin 3264) :
  (rootWord g r.val).length=6 ∧
  (rootWord g r.val).sum=15 ∧
  guardWord (rootWord g r.val)=g % 2 ∧
  ∀ k < 6,(rootWord g r.val).getD k 0 ≤ rootCap k:=by
 have hm:=rootWord_mem g r
 unfold rootFullList at hm
 obtain ⟨hmem,hguard⟩:=List.mem_filter.mp hm
 obtain ⟨hlen,hsum,hbound⟩:=mem_lexWords hmem
 have hlen6 : (rootWord g r.val).length=6:=hlen
 refine ⟨hlen6,hsum,beq_iff_eq.mp hguard,?_⟩
 intro k hk
 have hb:=hbound k (by omega)
 have h10 : ([5,7,8,9,9,9] : List Nat).getD k 0=rootCap k:=by
  match k,hk with
  | 0,_ | 1,_ | 2,_ | 3,_ | 4,_ | 5,_=>rfl
 rw [h10] at hb
 rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega : k < (rootWord g r.val).length)]
 exact hb
theorem word_agreement (cs : List Nat) (s : Nat) : Frozen.words cs s=lexWords cs s:=by
 induction cs generalizing s with
 | nil=>rfl
 | cons c cs ih =>
  unfold Frozen.words lexWords
  congr 1
  funext j
  rw [ih]
theorem binary_book (g : Fin 2) : Frozen.roots g.val=rootFullList g.val:=by
 unfold Frozen.roots rootFullList
 rw [word_agreement,Nat.mod_eq_of_lt g.isLt]
 rfl
abbrev Root:=Fin 3264
abbrev Dig:=Fin 6
def rk (g : Fin 2) (i : Root) (d : Nat):=(rootWord g.val i.val).getD d 0
theorem frozen (g : Fin 2) (i : Root) (d : Nat) : C4Gates.frozenBooks.roots g i d=rk g i d:=by
 simp only [C4Gates.frozenBooks,binary_book,rk,rootWord_eq_getD]
theorem digit_limit (g : Fin 2) (i : Root) (j : Nat) (hj : j < 6) : rk g i j ≤ 10 :=
 Nat.le_trans ((rootWord_spec g.val i).2.2.2 j hj) (Nat.le_trans (rootCap_bounds j).2 (by decide))
end
end A156.G2.ClipBridge.Pop.Crown
end
section
namespace A156.G2.ClipBridge.Pop.Crown
noncomputable section
open scoped Classical
open A156.Tail
open A156.C4 (ratSum)
variable {A : Type} {a b x y : Nat}
def base:=16384
def pack (f : A→ Nat) : List A→ Nat
 | []=>0
 | i :: xs=>f i + base * pack f xs
def bits (p : A→ Bool):=pack (fun i ↦ if p i then 1 else 0)
def ones (xs : List A):=pack (fun _ ↦ 1) xs
theorem split_and (ha : a < base) (hb : b < base) (x y : Nat) :
  (a + base*x) &&& (b + base*y)=(a &&& b) + base * (x &&& y):=by
 have pos : 0 < base:=by decide
 have low (n m : Nat) (h : n < base) : (n + base*m) % 2^14=n:=by
  change (n + base*m) % base=n
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
 have high (n m : Nat) (h : n < base) : (n + base*m) >>> 14=m:=by
  rw [Nat.shiftRight_eq_div_pow]
  change (n + base*m) / base=m
  rw [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt h,Nat.zero_add]
 rw [← Nat.mod_add_div ((a + base*x) &&& (b + base*y)) (2^14)]
 rw [Nat.and_mod_two_pow,low _ _ ha,low _ _ hb,← Nat.shiftRight_eq_div_pow,
  Nat.shiftRight_and_distrib,high _ _ ha,high _ _ hb]
 rfl
theorem overlay (p q : A→ Bool) (xs : List A) :
   bits p xs &&& bits q xs=bits (fun i ↦ p i && q i) xs:=by
 unfold bits
 induction xs with
 | nil=>simp [pack]
 | cons i xs ih =>
   simp only [pack]
   rw [split_and (by split <;> decide) (by split <;> decide),ih]
   apply congrArg (· + _)
   have two (a b : Bool) :
       (if a then 1 else 0 : Nat) &&& (if b then 1 else 0) =
       if a && b then 1 else 0:=by cases a <;> cases b <;> decide
   exact two _ _
def below (U V t : Nat):=(((15+t)*U - V) &&& (16*U)) / 16
theorem pack_plus (f g : A→ Nat) (xs : List A) :
  pack (fun i ↦ f i + g i) xs=pack f xs + pack g xs:=by
 induction xs with
 | nil=>rfl
 | cons a xs ih=>rw [pack,pack,pack,ih,Nat.mul_add]; omega
theorem pack_times (f : A→ Nat) (k : Nat) (xs : List A) :
  pack (fun i ↦ k * f i) xs=k * pack f xs:=by
 induction xs with
 | nil=>simp [pack]
 | cons a xs ih =>
  rw [pack,pack,ih,Nat.mul_add,← Nat.mul_assoc base,Nat.mul_comm base k,
   Nat.mul_assoc]
theorem constant (xs : List A) (k : Nat) : pack (fun _ ↦ k) xs=k * ones xs:=by
 simpa only [Nat.mul_one,ones] using pack_times (fun _ ↦ 1) k xs
theorem less_digit (a t : Nat) (ha : a ≤ 10) (ht : t ≤ 10) :
  (15+t-a) &&& 16=16 * (if a < t then 1 else 0):=by
 have small : ∀ n : Fin 26,n.val &&& 16=if 16 ≤ n.val then 16 else 0:=by decide
 rw [small ⟨15+t-a,by omega⟩]
 change (if 16 ≤ 15+t-a then 16 else 0)=_
 split <;> split <;> omega
theorem masked (xs : List A) (f : A→ Nat) (h : ∀ i,f i ≤ 10)
  (t : Nat) (ht : t ≤ 10) :
  pack (fun i ↦ 15+t-f i) xs &&& pack (fun _ ↦ 16) xs =
   pack (fun i ↦ 16 * (if f i < t then 1 else 0)) xs:=by
 induction xs with
 | nil=>simp [pack]
 | cons a xs ih =>
  simp only [pack]
  rw [split_and (by unfold base; omega) (by decide),ih,less_digit (f a) _ (h a) ht]
theorem below_eq (xs : List A) (f : A→ Nat) (h : ∀ i,f i ≤ 10)
  (t : Nat) (ht : t ≤ 10) :
  below (ones xs) (pack f xs) t=bits (fun i ↦ decide (f i < t)) xs:=by
 have e : (15+t)*ones xs=pack (fun i ↦ 15+t-f i) xs + pack f xs:=by
  rw [← constant,← pack_plus]
  exact congrArg (fun g ↦ pack g xs) (funext fun i ↦ by have:=h i; omega)
 rw [below,e,Nat.add_sub_cancel,← constant,masked xs f h t ht]
 simp only [bits,decide_eq_true_eq]
 rw [pack_times,Nat.mul_div_cancel_left _ (by decide)]
abbrev rows:=List.finRange 3264
abbrev Column:=Dig→ Nat
structure Data where
 unit : Nat
 column : Fin 2→ Column
def Data.Correct (D : Data) :=
 D.unit=ones rows ∧ ∀ c i,D.column c i=pack (fun t ↦ rk c t i) rows
theorem pack_mod (xs : List A) (f : A→ Nat) :
  pack f xs % 16383=(xs.map f).sum % 16383:=by
 induction xs with
 | nil=>rfl
 | cons a xs ih =>
  have b : base % 16383=1:=by decide
  rw [pack,List.map_cons,List.sum_cons]
  rw [Nat.add_mod,Nat.mul_mod,b,Nat.one_mul,ih,Nat.mod_mod,← Nat.add_mod]
def count (xs : List A) (p : A→ Bool):=(xs.map fun x=>if p x then 1 else 0 : List Nat).sum
theorem count_le (xs : List A) (p : A→ Bool) : count xs p ≤ xs.length:=by
 induction xs with
 | nil=>exact Nat.le_refl _
 | cons a xs ih =>
  simp only [count,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
  split <;> omega
theorem bit_total (p : Root→ Bool) : bits p rows % 16383=count rows p:=by
 have u:=count_le rows p
 unfold rows at u
 rw [List.length_finRange] at u
 rw [bits,pack_mod]
 exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt u (by decide))
end
end A156.G2.ClipBridge.Pop.Crown
end
section
namespace A156.G2.ClipBridge.Pop.Crown
noncomputable section
open scoped Classical
open A156.Tail
open A156.C4 (ratSum)
def digits (c : Fin 2) (i : Dig) (r : Nat) :=
 (rootWord c.val r).getD i.val 0
theorem at_rank (c : Fin 2) (i : Dig) (x : Root) : digits c i x.val=rk c x i :=
 rfl
def slab (c : Fin 2) (i : Dig) (a n : Nat) := pack (digits c i) (List.range' a n)
def series (a n : Nat) := ones (List.range' a n)
theorem pack_append {A : Type} (f : A→ Nat) (X Y : List A) :
    pack f (X ++ Y)=pack f X + base^X.length * pack f Y:=by
  induction X with
  | nil=>simp [pack]
  | cons a X ih =>
    rw [List.cons_append,pack,pack,ih,Nat.mul_add,List.length_cons,Nat.pow_succ,
      Nat.mul_comm (base ^ X.length) base,Nat.mul_assoc,Nat.add_assoc]
theorem slab_split (c : Fin 2) (i : Dig) (a n m : Nat) :
  slab c i a (n+m)=slab c i a n + base^n * slab c i (a+n) m:=by
 have h:=List.range'_append (s:=a) (step:=1) (m:=n) (n:=m)
 rw [Nat.one_mul] at h
 simp only [slab,← h,pack_append,List.length_range']
theorem pack_numbers {n : Nat} (f : Nat→ Nat) :
    pack (fun x : Fin n ↦ f x.val) (List.finRange n) = pack f (List.range' 0 n) := by
  have e : ((List.finRange n).map Fin.val) = List.range' 0 n := by
    rw [← List.range_eq_range']
    apply List.ext_getElem
    · simp
    intro i h h'
    simp
  rw [← e]
  generalize List.finRange n=xs
  induction xs with
  | nil=>rfl
  | cons a xs ih=>rw [List.map_cons,pack,pack,ih]
theorem read_selected (c : Fin 2) (i : Dig) :
  pack (fun x ↦ rk c x i) rows=slab c i 0 3264:=by
 have e : (fun x : Root ↦ rk c x i)=fun x : Root ↦ digits c i x.val :=
  funext fun x ↦ (at_rank c i x).symm
 rw [e]
 exact pack_numbers (digits c i)
theorem unit_value : ones rows=series 0 3264:=pack_numbers (fun _ ↦ 1)
abbrev SixCols:=Nat × Nat × Nat × Nat × Nat × Nat
def slice (c : Fin 2) (a n : Nat) : SixCols :=
 (slab c 0 a n,slab c 1 a n,slab c 2 a n,slab c 3 a n,slab c 4 a n,slab c 5 a n)
def merge (n : Nat) (x y : SixCols) : SixCols :=
 let f:=fun u v ↦ u + base^n * v
 (f x.1 y.1,f x.2.1 y.2.1,f x.2.2.1 y.2.2.1,f x.2.2.2.1 y.2.2.2.1,
  f x.2.2.2.2.1 y.2.2.2.2.1,f x.2.2.2.2.2 y.2.2.2.2.2)
theorem combine {c : Fin 2} {a n m : Nat} {x y : SixCols}
    (l : slice c a n=x) (r : slice c (a+n) m=y) :
    slice c a (n+m)=merge n x y:=by
  rw [← l,← r]
  simp only [slice,slab_split,merge]
def chunks4 (a b c d : Nat):=a + (b <<< 256) + (c <<< 512) + (d <<< 768)
def spread32:=chunks4
   0xffffffffffffffffffffffffffffffff
   0xffffffffffffffff000000000000000000000000000000000000000000000000
   0xffffffffffffffff
   0x0
def spread16:=chunks4
   0xffffffff0000000000000000000000000000000000000000ffffffffffffffff
   0xffffffffffffffff0000000000000000000000000000000000000000ffffffff
   0xffffffffffffffff0000000000000000000000000000000000000000
   0x0
def spread8:=chunks4
   0xffffffff00000000000000000000ffffffff00000000000000000000ffffffff
   0xffffffff00000000000000000000ffffffff00000000000000000000
   0xffffffff00000000000000000000ffffffff000000000000
   0xffffffff0000
def spread4:=chunks4
   0xffff0000000000ffff0000000000ffff0000000000ffff0000000000ffff
   0xff0000000000ffff0000000000ffff0000000000ffff0000000000ffff000000
   0xffff0000000000ffff0000000000ffff0000000000ffff0000000000ff
   0xffff0000000000ffff0000
def spread2:=chunks4
   0xf00000ff00000ff00000ff00000ff00000ff00000ff00000ff00000ff00000ff
   0xff00000ff00000ff00000ff00000ff00000ff00000ff00000ff00000ff00000f
   0xff00000ff00000ff00000ff00000ff00000ff00000ff00000ff00000ff00000
   0xff00000ff00000ff00000ff0000
def spread1:=chunks4
   0xf003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f
   0xf003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00
   0xf003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c0
   0x3c00f003c00f003c00f003c00f003c
def spread (x : Nat) :=
 let x:=(x ||| (x <<< 320)) &&& spread32
 let x:=(x ||| (x <<< 160)) &&& spread16
 let x:=(x ||| (x <<< 80)) &&& spread8
 let x:=(x ||| (x <<< 40)) &&& spread4
 let x:=(x ||| (x <<< 20)) &&& spread2
 let x:=(x ||| (x <<< 10)) &&& spread1
 x
def triple (a b c : Nat):=spread a + base^64 * (spread b + base^64 * spread c)
def fill (n : Nat):=(base^n - 1) / 16383
theorem series_formula {A : Type} (xs : List A) : base^xs.length=16383 * ones xs + 1:=by
  induction xs with
  | nil=>rfl
  | cons a xs ih =>
    rw [List.length_cons,Nat.pow_succ,ih]
    unfold ones
    rw [pack]
    unfold base
    omega
theorem series_value (n : Nat) : fill n=series 0 n:=by
 have e := series_formula (List.range' 0 n)
 rw [List.length_range'] at e
 rw [fill,e,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]
 rfl
def readSix (x : SixCols) (i : Dig) :=
 match i.val with
 | 0=>x.1
 | 1=>x.2.1
 | 2=>x.2.2.1
 | 3=>x.2.2.2.1
 | 4=>x.2.2.2.2.1
 | _=>x.2.2.2.2.2
theorem read_piece (c : Fin 2) (a n : Nat) (i : Dig) :
  readSix (slice c a n) i=slab c i a n:=by
 have k : ∀ j : Fin 6,j=0∨j=1∨j=2∨j=3∨j=4∨j=5:=by decide
 rcases k i with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
def columns (x y : SixCols) : Data :=
 ⟨fill 3264,fun c ↦ readSix (if c=0 then x else y)⟩
theorem validated {x y : SixCols} (hx : slice 0 0 3264=x) (hy : slice 1 0 3264=y) :
    (columns x y).Correct:=by
  constructor
  · exact (series_value 3264).trans unit_value.symm
  intro c i
  rw [read_selected,← hx,← hy]
  have e : c=0∨c=1:=by omega
  rcases e with rfl|rfl <;> exact read_piece _ _ _ _
end
end A156.G2.ClipBridge.Pop.Crown
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Crown
noncomputable section
open scoped Classical
open A156.Tail
open A156.C4 (ratSum)
def flatSlab0_0 : SixCols :=
  (triple 0x0 0x0 0x0,
   triple 0x0 0x0 0x0,
   triple 0x3333332222222222222222222111111111111111111100000000000000000000 0x5555555555555555555555554444444444444444444444444333333333333333 0x8888888888888887777777777777777777766666666666666666666666665555,
   triple 0x3321009988776544332211000999888877766554310099988877665543321100 0x6665554444333322221111009887666555444433332211000998876666555444 0x5443322211100008765444333222211110087665544433322221111000009887,
   triple 0x8022843153517191919393975420642042080802248653175171919199399597 0x4204206420642084208640821311531531753175319191973204006420420840 0x1313153153175310020420420642064208011313153153175317531975310200,
   triple 0x1989481302150708192839468135024635708198996813502617081923945968 0x241350246135704681359281023024135024613570819248130450246357048 0x1021302413502460103024135024613570801021302413502461357024681023)
theorem flatSlab0_0_ok : slice 0 0 192 = flatSlab0_0 := by decide +kernel
def flatSlab0_192 : SixCols :=
  (triple 0x0 0x0 0x0,
   triple 0x1111111111111111111111111111111111111111111111111111111111111110 0x1111111111111111111111111111111111111111111111111111111111111111 0x1111111111111111111111111111111111111111111111111111111111111111,
   triple 0x2222222222222211111111111111111111100000000000000000000000000008 0x5555554444444444444444444444444444433333333333333333333333322222 0x8888888887777777777777777666666666666666666665555555555555555555,
   triple 0x7544332211000099988777655443321100099988877776665555443322110006 0x1000009877665554443333222211110000099887765555444332211000099887 0x3221110006544333222111100765544333222111100009776555443333221111,
   triple 0x1771919193975342040640080808228486453153175317519751919393959751 0x864201131315315317531753197519753120204006420420808082864231315 0x1315315310220420420642042113131531531753175310200420206420208642,
   triple 0x4017081928357902415026708192894857902413502461370248192839485790 0x8135790102130241350246135702481357902130450246357081928357902130 0x2130241351013024135024635010213024135024613570023024350246570246)
theorem flatSlab0_192_ok : slice 0 192 192 = flatSlab0_192 := by decide +kernel
def flatCols0_0_384 : SixCols := merge 192 flatSlab0_0 flatSlab0_192
theorem flatCols0_0_384_ok : slice 0 0 384 = flatCols0_0_384 :=
  combine (a:=0) (n:=192) (m:=192) flatSlab0_0_ok flatSlab0_192_ok
def flatSlab0_384 : SixCols :=
  (triple 0x0 0x0 0x0,
   triple 0x2222222222222222222222222222222222222222222222222222222222222111 0x2222222222222222222222222222222222222222222222222222222222222222 0x2222222222222222222222222222222222222222222222222222222222222222,
   triple 0x2211111111111111111111111110000000000000000000000000000000000888 0x4444444444444444333333333333333333333333332222222222222222222222 0x8888888887777777777776666666666666666555555555555555555554444444,
   triple 0x99888776665554443322110009988877766665555444443333322211000543 0x4333222111100000988776655443332222111100009887766554443322111100 0x4322110004433222111006544332221110000876655443322111000008766554,
   triple 0x5320420406406408608082828643153153175317531975319753197393975113 0x1531731753197531020204040606208620842086421313151517517191973197 0x1131315312020420420421131315315317531002020404060620864201131315,
   triple 0x6813024150261370281928394681302413502461357024681357924839468010 0x4135046135702468102130415061570268157924681021304150261708137924 0x102130240213024135240102130241350246010213041506157024680102130)
theorem flatSlab0_384_ok : slice 0 384 192 = flatSlab0_384 := by decide +kernel
def flatSlab0_576 : SixCols :=
  (triple 0x0 0x0 0x0,
   triple 0x3333333333333333333333333333333333333333333333333333333333333333 0x3333333333333333333333333333333333333333333333333333333333333333 0x4444444443333333333333333333333333333333333333333333333333333333,
   triple 0x1111111111111111111111111111000000000000000000000000000000000000 0x4444444333333333333333333333333222222222222222222222222222211111 0x8888887777777776666666666665555555555555555444444444444,
   triple 0x7766655554443333222221110000998877766655554444333332222211110000 0x1110000987766554433222111100000987766554433332222111110000099887 0x1111100003211003322111005433221110006554332211110000765544332221,
   triple 0x2042064206208620864208428642313153153175317531975319753197539753 0x5317531002020404060620862086420113131515175317531975319753120204 0x9753197531131312020420421131315315310200404064206420113131515317,
   triple 0x2413502461570268135792683579021302413502461357024681357924683579 0x2461357010213041506157026813579010213041502461357024681357902130 0x1357924680102130213024130102130241351023041502461357010213041350)
theorem flatSlab0_576_ok : slice 0 576 192 = flatSlab0_576 := by decide +kernel
def flatCols0_384_768 : SixCols := merge 192 flatSlab0_384 flatSlab0_576
theorem flatCols0_384_768_ok : slice 0 384 384 = flatCols0_384_768 :=
  combine (a:=384) (n:=192) (m:=192) flatSlab0_384_ok flatSlab0_576_ok
def flatCols0_0_768 : SixCols := merge 384 flatCols0_0_384 flatCols0_384_768
theorem flatCols0_0_768_ok : slice 0 0 768 = flatCols0_0_768 :=
  combine (a:=0) (n:=384) (m:=384) flatCols0_0_384_ok flatCols0_384_768_ok
def flatSlab0_768 : SixCols :=
  (triple 0x0 0x0 0x0,
   triple 0x4444444444444444444444444444444444444444444444444444444444444444 0x4444444444444444444444444444444444444444444444444444444444444444 0x5555555555555555555555555555555555555555555555444444444444444444,
   triple 0x2222222222111111111111111111111111111111000000000000000000000000 0x6555555555555444444444444444433333333333333333333222222222222222 0x1111111111111111000000000000000000000000000000888877777766666666,
   triple 0x2111100000988776665544333322222111110000988776665554444333322222 0x544332211000654433222111000087665544322111100000876655444333222 0x3322221111100000987766555444333322221111100000210022110043221100,
   triple 0x1753197531020204204060642086420864208642131315315317531753197531 0x1020204040642113131531531753100202040060642086420113131531531753 0x2064208642086420113131531531753175319753197531113120204211313153,
   triple 0x6135702468102130241506135702468135792468102130241350246135702468 0x4102130415024010213024135024601021304506135702468010213024135024 0x4613570246813579010213024135024613570246813579010202130201021302)
theorem flatSlab0_768_ok : slice 0 768 192 = flatSlab0_768 := by decide +kernel
def flatSlab0_960 : SixCols :=
  (triple 0x0 0x0 0x0,
   triple 0x5555555555555555555555555555555555555555555555555555555555555555 0x6666666666666666666666666666666666666666666666666655555555555555 0x7777777777777777777666666666666666666666666666666666666666666666,
   triple 0x5555555444444444444333333333333333322222222222222222222111111111 0x2222211111111111111111111000000000000000000000000088777766666655 0x877666655555544444444433333333333322222222222,
   triple 0x3221100543322111000765543321111000076554433322211110000987765543 0x1000087655443222111100000876655444333222211110000010211032110043 0x6554433322211110000000210043221043221100054432221110065443322211,
   triple 0x204042113131531531002004006420642011313153153175317531002004006 0x1753100220400620642086420113131531531753175319753111020211313102 0x1313153153175317531120113100200411313153102004204204211313153153,
   triple 0x2130413010213024135010230450246135701021302413502461357010230450 0x5024601013045046135702468010213024135024613570246801102101021310 0x1021302413502461357002010201023001021302410230241352401021302413)
theorem flatSlab0_960_ok : slice 0 960 192 = flatSlab0_960 := by decide +kernel
def flatCols0_768_1152 : SixCols := merge 192 flatSlab0_768 flatSlab0_960
theorem flatCols0_768_1152_ok : slice 0 768 384 = flatCols0_768_1152 :=
  combine (a:=768) (n:=192) (m:=192) flatSlab0_768_ok flatSlab0_960_ok
def flatSlab0_1152 : SixCols :=
  (triple 0x1111111111111000000000000000000000000000000000000000000000000000 0x1111111111111111111111111111111111111111111111111111111111111111 0x1111111111111111111111111111111111111111111111111111111111111111,
   triple 0x777777777777777777777777777777777777777777777777777 0x0 0x0,
   triple 0x766555544444433333333322222222222211111111111111110 0x3333322222222222222222222111111111111111111111100000000000000000 0x5555555555555555555544444444444444444444444444433333333333333333,
   triple 0x5554433221100010110032110043322110054332211100065544333222111007 0x1000099888766544332211000998887665554433221100099988887777666655 0x5444333222211110000098877665554444333222111000098877655443322111,
   triple 0x4208282848486011202011313102020424211313153153102020420420642421 0x1975320420060080808282864315315717519191939397542064206420864086 0x1531531753175319753102020404206420620840820864213131551717191973,
   triple 0x5792839485968101021301021310213021301021302413510213024135024350 0x9246813024506708192839468130241061370819283946813502461357024813 0x3024135024613570246810213041350246157048179246810213015061708137)
theorem flatSlab0_1152_ok : slice 0 1152 192 = flatSlab0_1152 := by decide +kernel
def flatSlab0_1344 : SixCols :=
  (triple 0x1111111111111111111111111111111111111111111111111111111111111111 0x1111111111111111111111111111111111111111111111111111111111111111 0x1111111111111111111111111111111111111111111111111111111111111111,
   triple 0x1111111111100000000000000000000000000000000000000000000000000000 0x1111111111111111111111111111111111111111111111111111111111111111 0x1111111111111111111111111111111111111111111111111111111111111111,
   triple 0x88888888888877777777777777776666666666666666666655555 0x3333333332222222222222222211111111111111111100000000000000000000 0x8887777777777776666666666666555555555555554444444444444444333333,
   triple 0x4332221100054433222110065443322211100006544433322221110000087665 0x2111000009987654332211000099887544332211000099988877776666555444 0x1005433221110006554332110000765332211100009877554332110000987532,
   triple 0x828428486402020420424211313153153175312042042064204208642011313 0x1971975312004000808082864231315771919193975342042064206420840842 0x421131315315310200400606420113515175175310020400600808420113577,
   triple 0x9283794857910213024132401021302413502460302413502463570246801021 0x7028135790230567081928357902130017081928357902413502461357048157 0x4130102130241351023045061357010041502613570102045067081579010001)
theorem flatSlab0_1344_ok : slice 0 1344 192 = flatSlab0_1344 := by decide +kernel
def flatCols0_1152_1536 : SixCols := merge 192 flatSlab0_1152 flatSlab0_1344
theorem flatCols0_1152_1536_ok : slice 0 1152 384 = flatCols0_1152_1536 :=
  combine (a:=1152) (n:=192) (m:=192) flatSlab0_1152_ok flatSlab0_1344_ok
def flatCols0_768_1536 : SixCols := merge 384 flatCols0_768_1152 flatCols0_1152_1536
theorem flatCols0_768_1536_ok : slice 0 768 768 = flatCols0_768_1536 :=
  combine (a:=768) (n:=384) (m:=384) flatCols0_768_1152_ok flatCols0_1152_1536_ok
def flatCols0_0_1536 : SixCols := merge 768 flatCols0_0_768 flatCols0_768_1536
theorem flatCols0_0_1536_ok : slice 0 0 1536 = flatCols0_0_1536 :=
  combine (a:=0) (n:=768) (m:=768) flatCols0_0_768_ok flatCols0_768_1536_ok
def flatSlab0_1536 : SixCols :=
  (triple 0x1111111111111111111111111111111111111111111111111111111111111111 0x1111111111111111111111111111111111111111111111111111111111111111 0x1111111111111111111111111111111111111111111111111111111111111111,
   triple 0x2222222222222222222222222222222222222222222222222222222222111111 0x3333333333333333322222222222222222222222222222222222222222222222 0x3333333333333333333333333333333333333333333333333333333333333333,
   triple 0x2222222222221111111111111111000000000000000000000000000000888888 0x88888877777666666555555544444444433333333333222 0x8887655544444333333333222222222222211111111111111110000000000000,
   triple 0x7443221110009886433221110000998887776665554444333221111000332211 0x4333322222111000032211022110322100642000043221000086421100000988 0x1101000011000763110000987433211000098753322111000009988777666554,
   triple 0x600808208421315771919319753204204206406408620820828642864202042 0x862086420842864202020231315040060135753100600862013577197531020 0x2023053160620115717531000060080862011357171971975312020420420606,
   triple 0x3067081792681020017081792468130241350261370268179283579468021302 0x7026813579268357910213202130304506000024645067026800001702468102 0x210513506157010061357012506708137901000617028135790213024135061)
theorem flatSlab0_1536_ok : slice 0 1536 192 = flatSlab0_1536 := by decide +kernel
def flatSlab0_1728 : SixCols :=
  (triple 0x1111111111111111111111111111111111111111111111111111111111111111 0x1111111111111111111111111111111111111111111111111111111111111111 0x1111111111111111111111111111111111111111111111111111111111111111,
   triple 0x4444444444444444444444444444444444444444444444444444444444444443 0x6555555555555555555555555555555555555555555555555555555555554444 0x7777777777777777776666666666666666666666666666666666666666666666,
   triple 0x5444333333222222222221111111111111110000000000000000000000000008 0x877664333332222222221111111111111100000000000000000000000008876 0x1111110000000000007665322222221111111111111110000000000000000000,
   triple 0x600620000876221000008764322111000009887766544333222221111100002 0x10310510007651100007655321111000098776655433322211111000001000 0x2111005543332211100002065210006544322211100008654443322221111000,
   triple 0x1060157531000600864201135171731975310202040060620864208642086420 0x11020155310006064201131517531753100202040062062086420864200234 0x1531532024204264241201100406421131153153175310224202064206420864,
   triple 0x4006000246012067024680100506157024681021304506157024681357924681 0x8101005001350120613570102050246135701021304504615702468135791000 0x3024130210241302430020401050240102302413502460010243502461357024)
theorem flatSlab0_1728_ok : slice 0 1728 192 = flatSlab0_1728 := by decide +kernel
def flatCols0_1536_1920 : SixCols := merge 192 flatSlab0_1536 flatSlab0_1728
theorem flatCols0_1536_1920_ok : slice 0 1536 384 = flatCols0_1536_1920 :=
  combine (a:=1536) (n:=192) (m:=192) flatSlab0_1536_ok flatSlab0_1728_ok
def flatSlab0_1920 : SixCols :=
  (triple 0x2222222222222222222222222222222222222222222221111111111111111111 0x2222222222222222222222222222222222222222222222222222222222222222 0x2222222222222222222222222222222222222222222222222222222222222222,
   triple 0x7777777777777777777 0x0 0x0,
   triple 0x1111111111110000000000000000000000000000000006554433222222211111 0x4444444433333333333333333333332222222222222222222222111111111111 0x8888777777777777666666666666666655555555555555555555444444444444,
   triple 0x4443322110009988877766665555444443333221110000103121543321154332 0x1110000098877665443322111100009887766544332221110000998887776655 0x1000543322211100654433222111000087665544332211100000876654433221,
   triple 0x8408082828643153153175317531975319731939739750110211002024211313 0x5319753102020400606080842086421313153571719719319753204204206040 0x1531022042042042113131531531753100202040406062086420113115151717,
   triple 0x481928394681302413502461357024681379283594681010012010210201021 0x3570246810213045061708157924681021302106170281792468130241350637 0x3024101302413524010213024135024601021304150615702468010230415061)
theorem flatSlab0_1920_ok : slice 0 1920 192 = flatSlab0_1920 := by decide +kernel
def flatSlab0_2112 : SixCols :=
  (triple 0x2222222222222222222222222222222222222222222222222222222222222222 0x2222222222222222222222222222222222222222222222222222222222222222 0x2222222222222222222222222222222222222222222222222222222222222222,
   triple 0x1111111111111111111111111111111111111111111111111111111111100000 0x2222222222222222221111111111111111111111111111111111111111111111 0x3333333333333332222222222222222222222222222222222222222222222222,
   triple 0x2222222222222111111111111111111000000000000000000000000000088888 0x8888887777777666655555554444444443333333333332 0x8885544444333333322222222222111111111111111000000,
   triple 0x8753221100000998875543322110000998877766655444333222111000043221 0x6543322221111100003211003321100510032110007531100009874332110009 0x3322211111000002100060000821000086421100000988744322111000988776,
   triple 0x1357719197531202006008080828642313153153175731971931973975311313 0x1577197319753197531131312004042155340606201357175310020600808201 0x7173197531975311116017531000842013577197531020060080820842131315,
   triple 0x1000170813579021340670819283579021302413502157028179248357901021 0x4101702681357924680102130230413001305061570000613570105067081790 0x615702468135790120600246067046800001702468102306708179268102130)
theorem flatSlab0_2112_ok : slice 0 2112 192 = flatSlab0_2112 := by decide +kernel
def flatCols0_1920_2304 : SixCols := merge 192 flatSlab0_1920 flatSlab0_2112
theorem flatCols0_1920_2304_ok : slice 0 1920 384 = flatCols0_1920_2304 :=
  combine (a:=1920) (n:=192) (m:=192) flatSlab0_1920_ok flatSlab0_2112_ok
def flatCols0_1536_2304 : SixCols := merge 384 flatCols0_1536_1920 flatCols0_1920_2304
theorem flatCols0_1536_2304_ok : slice 0 1536 768 = flatCols0_1536_2304 :=
  combine (a:=1536) (n:=384) (m:=384) flatCols0_1536_1920_ok flatCols0_1920_2304_ok
def flatSlab0_2304 : SixCols :=
  (triple 0x2222222222222222222222222222222222222222222222222222222222222222 0x3333333333332222222222222222222222222222222222222222222222222222 0x3333333333333333333333333333333333333333333333333333333333333333,
   triple 0x4444444444444444444444443333333333333333333333333333333333333333 0x7776666666665555555555555555555555555554444444444444 0x0,
   triple 0x1110000000000000000000008844433333222222221111111111111000000000 0x1101000000007221111110000000000000000008333222211111 0x2222222211111111111111111111111111111111000000000000000000000000,
   triple 0x8766554432221111000001000011000751100009877432110000987766554 0x3322221110002110654311101004110007655443322111100000600600087210 0x1111000098877666555444433332222111110000998887776666555544444333,
   triple 0x6201131315117317531975311153160640137175310020000808620113131511 0x2086428428642214111153130310606401131315131753175311060173100008 0x6420864213131531531753175319731975319753204204206420642086420864,
   triple 0x2680102130450461357024680113506137000613570102567081379010213045 0x7924683794681242012313540353061370102130435024613570006004601670 0x3579246810213024135024613570268135792468130241350246135702468135)
theorem flatSlab0_2304_ok : slice 0 2304 192 = flatSlab0_2304 := by decide +kernel
def flatSlab0_2496 : SixCols :=
  (triple 0x3333333333333333333333333333333333333333333333333333333333333333 0x3333333333333333333333333333333333333333333333333333333333333333 0x3333333333333333333333333333333333333333333333333333333333333333,
   triple 0x0 0x1111111111111111111111111111100000000000000000000000000000000000 0x2222222221111111111111111111111111111111111111111111111111111111,
   triple 0x5555555444444444444444433333333333333333333332222222222222222222 0x88888877777777766666666666655555555 0x8888777776444443333333322222222222211111111111111111100,
   triple 0x1110000766544322110000087665443332221111000009887766655443322221 0x8877766655544333322222111100032211043221100054432211100065443322 0x1111100002110321100110007511000098533211000098775332211110000099,
   triple 0x5317531020040060608642011311515317317531975310202042020606086208 0x2042042062060862086420864284202020211313153102004042064211313151 0x8642086420202113110606201371753100060080862011315717197319753120,
   triple 0x1350246102304506170246801023041350461357024681021302435061702681 0x1302413504617026813579246837910213201021302410230413502401021304 0x1357924681021010235061570006135701406708137901020061702681357902)
theorem flatSlab0_2496_ok : slice 0 2496 192 = flatSlab0_2496 := by decide +kernel
def flatCols0_2304_2688 : SixCols := merge 192 flatSlab0_2304 flatSlab0_2496
theorem flatCols0_2304_2688_ok : slice 0 2304 384 = flatCols0_2304_2688 :=
  combine (a:=2304) (n:=192) (m:=192) flatSlab0_2304_ok flatSlab0_2496_ok
def flatSlab0_2688 : SixCols :=
  (triple 0x3333333333333333333333333333333333333333333333333333333333333333 0x4444444444444444444444444444443333333333333333333333333333333333 0x4444444444444444444444444444444444444444444444444444444444444444,
   triple 0x3333333333333333333333332222222222222222222222222222222222222222 0x7665554444444444444444444333333333 0x0,
   triple 0x1111100000000000000000008854433322222211111111111100000000000000 0x1210002110000000000000000844332211 0x3333333322222222222222222222222111111111111111111111111111111000,
   triple 0x1000098776554332111000000000060071000087642110000098877665443222 0x7766655544443333222221111100001234430008654443332110000110530075 0x1110000087665544332222111100000988776665554433332222211110000988,
   triple 0x7753100200400600840864202056017100842011357719753102020400600840 0x3153153175317531975319753197531212044750204204206408420040132013 0x4208642011313151517531753197531020204204206064208642086208642131,
   triple 0x135701023045067048135790200600617046801000170246810213045067048 0x1302413502461357024681357924682011302020030241350370468005005700 0x3570246801021304150246135702468102130241350613570246813792468102)
theorem flatSlab0_2688_ok : slice 0 2688 192 = flatSlab0_2688 := by decide +kernel
def flatSlab0_2880 : SixCols :=
  (triple 0x4444444444444444444444444444444444444444444444444444444444444444 0x4444444444444444444444444444444444444444444444444444444444444444 0x5555555555555555544444444444444444444444444444444444444444444444,
   triple 0x1111111111000000000000000000000000000000000000000000000000000000 0x2222222222222211111111111111111111111111111111111111111111111111 0x77766554444433333333333333333222222222222222222,
   triple 0x888877777766666666655555555555544444444444443333333333 0x88777633332222222211111111111111000000000000000000 0x21110100000021100000000000000877622111111000000,
   triple 0x1111100000210032211043221100054433221100065443321100007665443221 0x4432221110000010210310007511000098763321100000987766555433332222 0x4333322222111110012112325432053075544333110000021200810000876654,
   triple 0x9753197531113102020211313153102020404064211313155175310200400606 0x3117517519753111000106401371753100206008086420113131531175317531 0x2642086420864208210221231133714013131531737531100171008420113115,
   triple 0x246813579010210213201021302410213041502401021301502461023045061 0x2450261370246801123061370006135701030670813579010213024502461357 0x4135702468135792801012011212000700213024041357001006070468010230)
theorem flatSlab0_2880_ok : slice 0 2880 192 = flatSlab0_2880 := by decide +kernel
def flatSlab0_3072 : SixCols :=
  (triple 0x5555555555555555555555555555555555555555555555555555555555555555 0x5555555555555555555555555555555555555555555555555555555555555555 0x5555555555555555555555555555555555555555555555555555555555555555,
   triple 0x0 0x1111111111111111111111111110000000000000000000000000000000000000 0x7777766666665555555544333333322222222222222222221111111111111111,
   triple 0x3333332222222222222222222211111111111111111111111110000000000000 0x1111000000000000000000000008877776666665555555544444444433333333 0x2110032211003221110033655440076655543210000000008776666522111111,
   triple 0x1100008665443222211110000087665544433322221111000009887766655544 0x987765433322211111000001021003221004322110054432100065442221 0x1102102021210213213220010314302020044408322110000103210300765111,
   triple 0x3175310200400642064208642011313153153175317531975310202042042064 0x7531002020062064086420864200211310202421131313102004064211315315 0x110210211221021112211011022210213101270240408600110022160113753,
   triple 0x3502460023045024613570246801021302413502461357024681021302413502 0x1357010214504613702468135791001021021020102132410230502401020241 0x11000001011100120102101001200000200000326370281010101017010024)
theorem flatSlab0_3072_ok : slice 0 3072 192 = flatSlab0_3072 := by decide +kernel
def flatCols0_2880_3264 : SixCols := merge 192 flatSlab0_2880 flatSlab0_3072
theorem flatCols0_2880_3264_ok : slice 0 2880 384 = flatCols0_2880_3264 :=
  combine (a:=2880) (n:=192) (m:=192) flatSlab0_2880_ok flatSlab0_3072_ok
def flatCols0_2688_3264 : SixCols := merge 192 flatSlab0_2688 flatCols0_2880_3264
theorem flatCols0_2688_3264_ok : slice 0 2688 576 = flatCols0_2688_3264 :=
  combine (a:=2688) (n:=192) (m:=384) flatSlab0_2688_ok flatCols0_2880_3264_ok
def flatCols0_2304_3264 : SixCols := merge 384 flatCols0_2304_2688 flatCols0_2688_3264
theorem flatCols0_2304_3264_ok : slice 0 2304 960 = flatCols0_2304_3264 :=
  combine (a:=2304) (n:=384) (m:=576) flatCols0_2304_2688_ok flatCols0_2688_3264_ok
def flatCols0_1536_3264 : SixCols := merge 768 flatCols0_1536_2304 flatCols0_2304_3264
theorem flatCols0_1536_3264_ok : slice 0 1536 1728 = flatCols0_1536_3264 :=
  combine (a:=1536) (n:=768) (m:=960) flatCols0_1536_2304_ok flatCols0_2304_3264_ok
def flatCols0_0_3264 : SixCols := merge 1536 flatCols0_0_1536 flatCols0_1536_3264
theorem flatCols0_0_3264_ok : slice 0 0 3264 = flatCols0_0_3264 :=
  combine (a:=0) (n:=1536) (m:=1728) flatCols0_0_1536_ok flatCols0_1536_3264_ok

end
end A156.G2.ClipBridge.Pop.Crown
end
end

