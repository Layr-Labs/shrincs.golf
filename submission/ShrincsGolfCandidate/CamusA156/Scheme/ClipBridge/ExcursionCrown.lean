-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.ClipBridge.Weights
import ShrincsGolfCandidate.CamusText.MathBlocks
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
def rootSuff (pos rem s par : Nat) : List (List Nat) :=
 (lexWords (List.replicate rem 8) s).filter (fun w=>guardSuff pos w == par % 2)
def rootFullList (g : Nat) : List (List Nat) :=
 (lexWords [8,8,8,8,8,8] 17).filter (fun w=>guardWord w == g % 2)
def rootCountSpec (pos : Nat) : Nat→ Nat→ Nat→ Nat
 | 0,s,par=>if s=0∧par % 2=0 then 1 else 0
 | rem + 1,s,par =>
   ((List.range (min 8 s + 1)).map fun j =>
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
         ((List.range (min 8 s + 1)).map fun j =>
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
  rootCount 0 6 17 0=9306∧rootCount 0 6 17 1=9306:=by
 decide +kernel
def pickDigit (cnt : Nat→ Nat) : Nat→ Nat→ Nat→ Nat × Nat
 | 0,d,r=>(d,r)
 | fuel + 1,d,r =>
   let c:=cnt d
   if r < c then (d,r) else pickDigit cnt fuel (d + 1) (r - c)
def unrankRootFull (pos : Nat) : Nat→ Nat→ Nat→ Nat→ List Nat
 | 0,_,_,_=>[]
 | rem + 1,s,par,rank =>
     let cap:=min 8 s
     let cnt := fun j =>
       rootCount (pos + 1) rem (s - j) ((par + if pos % 2=1 then j else 0) % 2)
     let (j,remRank):=pickDigit cnt cap 0 rank
     j :: unrankRootFull (pos + 1) rem (s - j)
       ((par + if pos % 2=1 then j else 0) % 2) remRank
def rootWord (g r : Nat) : List Nat :=
 let g' := g % 2
 let n:=rootCount 0 6 17 g'
 unrankRootFull 0 6 17 g' (r * n / 9306)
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
     (List.range (min 8 s + 1)).flatMap fun j =>
       (rootSuff (pos + 1) rem (s - j) ((par + if pos % 2=1 then j else 0) % 2)).map
         (j :: ·):=by
 unfold rootSuff
 simp only [List.replicate_succ,lexWords,List.filter_flatMap,List.filter_map]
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
   unfold rootSuff rootCountSpec lexWords
   by_cases hs : s=0
   · subst hs
     simp only [List.replicate_zero,ite_true,List.filter_cons,List.filter_nil,guardSuff]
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
theorem rootFullList_eq_rootSuff (g : Nat) : rootFullList g=rootSuff 0 6 17 g:=by
 unfold rootFullList rootSuff
 change (lexWords (List.replicate 6 8) 17).filter (fun w=>guardWord w == g % 2) =
  (lexWords (List.replicate 6 8) 17).filter (fun w=>guardSuff 0 w == g % 2)
 apply List.filter_congr
 intro w hw
 have hlen : w.length=6:=(mem_lexWords hw).1
 rw [guardSuff_zero_len6 w hlen]
theorem rootFullList_length (g : Nat) :
  (rootFullList g).length=rootCount 0 6 17 (g % 2):=by
 rw [rootFullList_eq_rootSuff,rootSuff_length_eq_count 0 6 17 g (by decide)]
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
     unfold rootSuff unrankRootFull lexWords
     simp [guardSuff,hp]
   · omega
 | succ rem ih =>
   rw [rootSuff_succ]
   have hsum : r < ((List.range' 0 (min 8 s + 1)).map fun j =>
       ((rootSuff (pos + 1) rem (s - j)
         ((par + if pos % 2=1 then j else 0) % 2)).map (j :: ·)).length).sum:=by
     rw [← List.range_eq_range']
     have hlen:=rootSuff_length_eq_count pos (rem + 1) s par hs
     rw [rootSuff_succ,List.length_flatMap] at hlen
     omega
   have hstep:=flatMap_range'_getElem?
     (fun j=>(rootSuff (pos + 1) rem (s - j)
       ((par + if pos % 2=1 then j else 0) % 2)).map (j :: ·))
     (min 8 s + 1) 0 r hsum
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
theorem rootWord_eq_getElem? (g : Nat) (r : Fin 9306) :
   (rootFullList g)[r.val * (rootFullList g).length / 9306]? = some (rootWord g r.val):=by
 rw [rootFullList_length,rootFullList_eq_rootSuff]
 have hn : 0 < rootCount 0 6 17 (g % 2):=by
   rcases Nat.mod_two_eq_zero_or_one g with h | h <;> rw [h]
   · rw [root_class_sizes.1]; decide
   · rw [root_class_sizes.2]; decide
 have hlt : r.val * rootCount 0 6 17 (g % 2) / 9306 < rootCount 0 6 17 (g % 2):=by
   have hmul : r.val * rootCount 0 6 17 (g % 2) < 9306 * rootCount 0 6 17 (g % 2) :=
     Nat.mul_lt_mul_of_pos_right r.isLt hn
   exact Nat.div_lt_of_lt_mul hmul
 have hmod : rootSuff 0 6 17 g=rootSuff 0 6 17 (g % 2):=by
   unfold rootSuff
   simp
 rw [hmod]
 exact unrankRootFull_eq_getElem? 0 6 17 (g % 2) _ (by decide) hlt
theorem rootWord_eq_getD (g : Nat) (r : Fin 9306) :
  rootWord g r.val=(rootFullList g).getD (r.val * (rootFullList g).length / 9306) []:=by
 rw [List.getD_eq_getElem?_getD,rootWord_eq_getElem? g r]
 rfl
theorem rootWord_mem (g : Nat) (r : Fin 9306) : rootWord g r.val ∈ rootFullList g :=
 List.mem_of_getElem? (rootWord_eq_getElem? g r)
theorem rootWord_spec (g : Nat) (r : Fin 9306) :
  (rootWord g r.val).length=6 ∧
  (rootWord g r.val).sum=17 ∧
  guardWord (rootWord g r.val)=g % 2 ∧
  ∀ k < 6,(rootWord g r.val).getD k 0 ≤ 8:=by
 have hm:=rootWord_mem g r
 unfold rootFullList at hm
 obtain ⟨hmem,hguard⟩:=List.mem_filter.mp hm
 obtain ⟨hlen,hsum,hbound⟩:=mem_lexWords hmem
 have hlen6 : (rootWord g r.val).length=6:=hlen
 refine ⟨hlen6,hsum,beq_iff_eq.mp hguard,?_⟩
 intro k hk
 have hb:=hbound k (by omega)
 have h10 : ([8,8,8,8,8,8] : List Nat).getD k 0=8:=by
  match k,hk with
  | 0,_ | 1,_ | 2,_ | 3,_ | 4,_ | 5,_=>rfl
 rw [h10] at hb
 rw [List.getD_eq_getElem?_getD,
  List.getElem?_eq_getElem (by omega : k < (rootWord g r.val).length)]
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
abbrev Root:=Fin 9306
abbrev Dig:=Fin 6
def rk (g : Fin 2) (i : Root) (d : Nat):=(rootWord g.val i.val).getD d 0
theorem frozen (g : Fin 2) (i : Root) (d : Nat) : C4Gates.frozenBooks.roots g i d=rk g i d:=by
 simp only [C4Gates.frozenBooks,binary_book,rk,rootWord_eq_getD]
theorem digit_limit (g : Fin 2) (i : Root) (j : Nat) (hj : j < 6) : rk g i j ≤ 10 :=
 Nat.le_trans ((rootWord_spec g.val i).2.2.2 j hj) (by decide)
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
abbrev rows:=List.finRange 9306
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
  pack (fun x ↦ rk c x i) rows=slab c i 0 9306:=by
 have e : (fun x : Root ↦ rk c x i)=fun x : Root ↦ digits c i x.val :=
  funext fun x ↦ (at_rank c i x).symm
 rw [e]
 exact pack_numbers (digits c i)
theorem unit_value : ones rows=series 0 9306:=pack_numbers (fun _ ↦ 1)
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
 ⟨fill 9306,fun c ↦ readSix (if c=0 then x else y)⟩
theorem validated {x y : SixCols} (hx : slice 0 0 9306=x) (hy : slice 1 0 9306=y) :
    (columns x y).Correct:=by
  constructor
  · exact (series_value 9306).trans unit_value.symm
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
   triple 0x2222222222222222222222211111111111111111111111110000000000000000 0x5555444444444444444444444444444433333333333333333333333333333332 0x7777777666666666666666666666666666655555555555555555555555555555,
   triple 0x8887777666655544433221088888777766665554443322108888777666554432 0x1000888777666655554444333222110088887777666665555444433322211008 0x1110000887766655544443333222211100088877766665555444443333222211,
   triple 0x5317531753175375375757786420864286428648648686887531753753757577 0x4864531531753175317531753753757564206420864208642864286486486867 0x6428642313153153175317531753175375342042064206420864208642864286,
   triple 0x2461357246835746857687802468135724683574685768782468357468576878 0x7468024135024613572468357468576802461357024681357246835746857680 0x3572468021302413502461357246835746802413502461357024681357246835)
theorem flatSlab0_0_ok : slice 0 0 192 = flatSlab0_0 := by decide +kernel
def flatSlab0_192 : SixCols :=
  (triple 0x0 0x0 0x0,
   triple 0x1111111111111111000000000000000000000000000000000000000000000000 0x1111111111111111111111111111111111111111111111111111111111111111 0x1111111111111111111111111111111111111111111111111111111111111111,
   triple 0x888888888888888888888888777777777777777777777777 0x3333332222222222222222222222222211111111111111111111111111110000 0x5555555555444444444444444444444444444433333333333333333333333333,
   triple 0x7777666555443321876655444333222211110000887766655544443333222221 0x2111008887777666655554443332211088887777766665555444333221108888 0x2221111000887776665555444433332221110088877776666555554444333322,
   triple 0x7531753753757577113131531531753175317531202042042064206420864208 0x4864865317531753175317537537575764208642086428642864864868687531 0x6428642864315315317531753175317537537542064206420864208642864286,
   triple 0x2468357468576878010213024135024613572468021302413502461357024681 0x7468571350246135724683574685768713570246813572468357468576871357 0x3572468357130241350246135724683574685713502461357024681357246835)
theorem flatSlab0_192_ok : slice 0 192 192 = flatSlab0_192 := by decide +kernel
def flatSlab0_384 : SixCols :=
  (triple 0x0 0x0 0x0,
   triple 0x1111111111111111111111111111111111111111111111111111111111111111 0x2222222222222222222222222222222211111111111111111111111111111111 0x2222222222222222222222222222222222222222222222222222222222222222,
   triple 0x7777777777777777666666666666666666666666665555555555555555555555 0x1111111100000000000000000000000088888888888888888888777777777777 0x3333333333333222222222222222222222222222211111111111111111111111,
   triple 0x3332222111110000877665554443333222211110008877766655554444333332 0x3222110088887777666655544433221076554433322211110000877665554443 0x3332222111000888777666655554444333222110088887777666665555444433,
   triple 0x4206420864208642131315315317531753175317532042042064206420864208 0x4864868675317531753175375375757711313153153175317531020204204206 0x6428642864864531531753175317531753753757564206420864208642864286,
   triple 0x2461357024681357102130241350246135724683571302413502461357024681 0x7468576802461357246835746857687801021302413502461357102130241350 0x3572468357468024135024613572468357468576802461357024681357246835)
theorem flatSlab0_384_ok : slice 0 384 192 = flatSlab0_384 := by decide +kernel
def flatSlab0_576 : SixCols :=
  (triple 0x0 0x0 0x0,
   triple 0x2222222222222222222222222222222222222222222222222222222222222222 0x2222222222222222222222222222222222222222222222222222222222222222 0x3333333333333333333333333333333333333333333333332222222222222222,
   triple 0x5555555555555555444444444444444444444444444433333333333333333333 0x7777777777777777777777777666666666666666666666666555555555555555 0x1111111111111111111111000000000000000000000000008888888888888888,
   triple 0x3332222211110000887766655544443333222211100088877766665555444443 0x8766554443332222111100000876655444333222211110000887766655544443 0x6555554444333322211100888777766665555444333221106544332221110000,
   triple 0x4208642086428642313153153175317531753175375342042064206420864208 0x20204204206420642086420113131531531753175317531202042042064206 0x864208642864286486486531753175317531753753757571131315315317531,
   triple 0x3570246813572468021302413502461357246835746802413502461357024681 0x102130241350246135702468010213024135024613572468021302413502461 0x7024681357246835746857135024613572468357468576870102130241350246)
theorem flatSlab0_576_ok : slice 0 576 192 = flatSlab0_576 := by decide +kernel
def flatSlab0_768 : SixCols :=
  (triple 0x0 0x0 0x0,
   triple 0x3333333333333333333333333333333333333333333333333333333333333333 0x3333333333333333333333333333333333333333333333333333333333333333 0x4444444444444444333333333333333333333333333333333333333333333333,
   triple 0x3333333333333333333333333322222222222222222222222222221111111111 0x6666555555555555555555555555555544444444444444444444444444333333 0x888888888888777777777777777777776666666666666666,
   triple 0x6655554444333332222111100088777666555544443333222111008887777666 0x877665554443333222211111000087766555444333322221111000887776 0x5544443332221100543322111000765544333222111100007655443332221111,
   triple 0x2064206420864208642864286431531531753175317531753753754206420642 0x7531020204204206420642086420864213131531531753175317531753204204 0x3175317537537575113131531531002020420420642064201131315315317531,
   triple 0x3502461357024681357246835713024135024613572468357468571350246135 0x1357102130241350246135702468135710213024135024613572468357130241 0x5724683574685768010213024135010213024135024613570102130241350246)
theorem flatSlab0_768_ok : slice 0 768 192 = flatSlab0_768 := by decide +kernel
def flatSlab0_960 : SixCols :=
  (triple 0x0 0x0 0x0,
   triple 0x4444444444444444444444444444444444444444444444444444444444444444 0x4444444444444444444444444444444444444444444444444444444444444444 0x4444444444444444444444444444444444444444444444444444444444444444,
   triple 0x2222222222222222222111111111111111111111111111111111000000000000 0x4444444444444444444444443333333333333333333333333333333222222222 0x8888888777777777777777766666666666666665555555555555555555555555,
   triple 0x5444433332222111000888777666655554444433332222111000888777666655 0x8766554443332222111100008877666555444433332222211110000887766655 0x2211000654433222111000065443322211100008766554443332222111100000,
   triple 0x1753175317531753753420420642064208642086428642864864531531753175 0x1131315315317531753175312020420420642064208642086428642313153153 0x3131531002020420420642011313153153175310020204204206420642086420,
   triple 0x5024613572468357468024135024613570246813572468357468024135024613 0x102130241350246135724680213024135024613570246813572468021302413 0x213024010213024135024601021302413502460102130241350246135702468)
theorem flatSlab0_960_ok : slice 0 960 192 = flatSlab0_960 := by decide +kernel
def flatSlab0_1152 : SixCols :=
  (triple 0x0 0x0 0x0,
   triple 0x5555555555555555555555555555555555555555555555555555555555555544 0x5555555555555555555555555555555555555555555555555555555555555555 0x6666665555555555555555555555555555555555555555555555555555555555,
   triple 0x2211111111111111111111111111111111000000000000000000000000000088 0x4444444444443333333333333333333333333333222222222222222222222222 0x8888887777777777776666666666665555555555555555555544444444,
   triple 0x88777666555544443333322221111000887776665555444433332221110043 0x3222111100008776655544433332222111110000877665554443333222211110 0x1110003211005433221110005433221110007655443332221111000076554433,
   triple 0x5320420420642064208642086428642864315315317531753175317537537511 0x1531753175310202042042064206420864208642131315315317531753175317 0x7537531131310020204204201131315315310020204204206420642011313153,
   triple 0x5713024135024613570246813572468357130241350246135724683574685701 0x4135024613571021302413502461357024681357102130241350246135724683 0x3574680102130102130241350102130241350102130241350246135701021302)
theorem flatSlab0_1152_ok : slice 0 1152 192 = flatSlab0_1152 := by decide +kernel
def flatSlab0_1344 : SixCols :=
  (triple 0x0 0x0 0x0,
   triple 0x6666666666666666666666666666666666666666666666666666666666666666 0x6666666666666666666666666666666666666666666666666666666666666666 0x7777777777777777777777777777777777776666666666666666666666666666,
   triple 0x2222222222211111111111111111111111111111110000000000000000000000 0x5555555555444444444444444433333333333333333333333332222222222222 0x1111111111000000000000000000000000008888777777777666666666555555,
   triple 0x2221111000088776665554444333322222111100008877666555444433332222 0x2221110000654433222111000087665544433322221111000008766554443332 0x2111110000877665554443333222211110002100432211000432211000654433,
   triple 0x5317531753120204204206420642086420864286423131531531753175317531 0x4204206420113131531531753100202042042064206420864201131315315317 0x864208642131315315317531753175317531131002020420113131531002020,
   triple 0x2461357246802130241350246135702468135724680213024135024613572468 0x241350246010213024135024601021302413502461357024680102130241350 0x7024681357102130241350246135724683570102010213024010213024010213)
theorem flatSlab0_1344_ok : slice 0 1344 192 = flatSlab0_1344 := by decide +kernel
def flatSlab0_1536 : SixCols :=
  (triple 0x0 0x0 0x0,
   triple 0x7777777777777777777777777777777777777777777777777777777777777777 0x8888888888888888888888888888888877777777777777777777777777777777 0x8888888888888888888888888888888888888888888888888888888888888888,
   triple 0x4444443333333333333333333322222222222222222222111111111111111111 0x1111111100000000000000000000000088777777666666555555555555444444 0x5555554444444443333333333333333222222222222222211111111111111111,
   triple 0x1110007655443332221111000076554433322211110000877665554443333222 0x1110000087665544433322221111000010321100321100543322111000543322 0x2110004322110006544332221110000654433222111000087665544433322221,
   triple 0x5315310020204204206420642011313153153175317531020204204206420642 0x4208642011313153153175317531753111002020113131002020420420113131 0x204201131315310020204204206420113131531531753100202042042064206,
   triple 0x241350102130241350246135701021302413502461357102130241350246135 0x3570246801021302413502461357246801010213010213010213024135010213 0x2130240102130240102130241350246010213024135024601021302413502461)
theorem flatSlab0_1536_ok : slice 0 1536 192 = flatSlab0_1536 := by decide +kernel
def flatSlab0_1728 : SixCols :=
  (triple 0x1111111111111111111111111111111111111111111111111111000000000000 0x1111111111111111111111111111111111111111111111111111111111111111 0x1111111111111111111111111111111111111111111111111111111111111111,
   triple 0x888888888888 0x0 0x0,
   triple 0x2221111111111111111111111110000000000000000000000000877776666555 0x4444444433333333333333333333333333332222222222222222222222222222 0x6666666666655555555555555555555555555554444444444444444444444444,
   triple 0x1008888777766665554443322108888877776666555444332210021002100432 0x2211100088877766665555444433322211008888777766666555544443332221 0x2221111000088776665554444333322221110008887776666555544444333322,
   triple 0x6867531753175317537537575778642086428642864864868688100201131002 0x4286486453153175317531753175375375756420642086420864286428648648 0x4208642864231315315317531753175317537534204206420642086420864286,
   triple 0x7680246135724683574685768780246813572468357468576878001020102010 0x6835746802413502461357246835746857680246135702468135724683574685 0x4681357246802130241350246135724683574680241350246135702468135724)
theorem flatSlab0_1728_ok : slice 0 1728 192 = flatSlab0_1728 := by decide +kernel
def flatSlab0_1920 : SixCols :=
  (triple 0x1111111111111111111111111111111111111111111111111111111111111111 0x1111111111111111111111111111111111111111111111111111111111111111 0x1111111111111111111111111111111111111111111111111111111111111111,
   triple 0x0 0x1111111111111111111111111111111111111111111111111111111111100000 0x1111111111111111111111111111111111111111111111111111111111111111,
   triple 0x8888888888888888888877777777777777777777777766666666666666666666 0x2222211111111111111111111111111000000000000000000000000000088888 0x4444444443333333333333333333333333333222222222222222222222222222,
   triple 0x5444333222211110000087665544433322221111000088776665554444333322 0x1110088877776666555544433322110888877777666655554443332211087665 0x2211110008877766655554444333322211100888777766665555544443333222,
   triple 0x420420642064208642011313153153175317531753120204204206420642086 0x8648653175317531753175375375757642086420864286428648648686800202 0x4286428643153153175317531753175375375420642064208642086428642864,
   triple 0x3024135024613570246801021302413502461357246802130241350246135702 0x4685713502461357246835746857687135702468135724683574685768701021 0x5724683571302413502461357246835746857135024613570246813572468357)
theorem flatSlab0_1920_ok : slice 0 1920 192 = flatSlab0_1920 := by decide +kernel
def flatSlab0_2112 : SixCols :=
  (triple 0x1111111111111111111111111111111111111111111111111111111111111111 0x1111111111111111111111111111111111111111111111111111111111111111 0x1111111111111111111111111111111111111111111111111111111111111111,
   triple 0x1111111111111111111111111111111111111111111111111111111111111111 0x2222222222211111111111111111111111111111111111111111111111111111 0x2222222222222222222222222222222222222222222222222222222222222222,
   triple 0x6666666666666665555555555555555555555555544444444444444444444444 0x88888888888888888888777777777777777777776666666666666 0x2222222222222222111111111111111111111111111100000000000000000000,
   triple 0x3322221111100008776655544433332222111100088777666555544443333322 0x4333222110076554433322211110000765544333222111100008776655544433 0x4433332222111000888777666655554444333222110088887777666665555444,
   triple 0x2064208642086421313153153175317531753175320420420642064208642086 0x2864864868600202042042064206420113131531531753175310202042042064 0x2086428642864864531531753175317531753753757564206420864208642864,
   triple 0x4613570246813571021302413502461357246835713024135024613570246813 0x8357468576801021302413502461357010213024135024613571021302413502 0x6813572468357468024135024613572468357468576802461357024681357246)
theorem flatSlab0_2112_ok : slice 0 2112 192 = flatSlab0_2112 := by decide +kernel
def flatSlab0_2304 : SixCols :=
  (triple 0x1111111111111111111111111111111111111111111111111111111111111111 0x1111111111111111111111111111111111111111111111111111111111111111 0x1111111111111111111111111111111111111111111111111111111111111111,
   triple 0x2222222222222222222222222222222222222222222222222222222222222222 0x2222222222222222222222222222222222222222222222222222222222222222 0x3333333333333333333333333333333333322222222222222222222222222222,
   triple 0x4444444444444444444333333333333333333333333333322222222222222222 0x7776666666666666666666666666555555555555555555555555444444444444 0x1110000000000000000000000000000000088888888888888887777777777777,
   triple 0x4433332222211110000887766655544443333222211100088877766665555444 0x8766554443332222111100000876655444333222211110000887766655544 0x1008887777666655555444433332221110065443322211100006544332221110,
   triple 0x2064208642086428642313153153175317531753175375342042064206420864 0x5310020204204206420642086420113131531531753175317531202042042064 0x3754206420642086420864286428648648600202042042064201131315315317,
   triple 0x4613570246813572468021302413502461357246835746802413502461357024 0x2460102130241350246135702468010213024135024613572468021302413502 0x8571350246135702468135724683574685701021302413502460102130241350)
theorem flatSlab0_2304_ok : slice 0 2304 192 = flatSlab0_2304 := by decide +kernel
def flatSlab0_2496 : SixCols :=
  (triple 0x1111111111111111111111111111111111111111111111111111111111111111 0x1111111111111111111111111111111111111111111111111111111111111111 0x1111111111111111111111111111111111111111111111111111111111111111,
   triple 0x3333333333333333333333333333333333333333333333333333333333333333 0x3333333333333333333333333333333333333333333333333333333333333333 0x4444444444444444433333333333333333333333333333333333333333333333,
   triple 0x3333333222222222222222222222222222222221111111111111111111111111 0x5555555555555555544444444444444444444444444443333333333333333333 0x88888888888877777777777766666666666666666666555,
   triple 0x1111000887776665555444433333222211110008877766655554444333322211 0x5443332221111000087766555444333322221111100008776655544433332222 0x4443333222211100054332211100054332211100076554433322211110000765,
   triple 0x7531753204204206420642086420864286428643153153175317531753175375 0x1315315317531753102020420420642064208642086421313153153175317531 0x4208642864286486400202042042011313153153100202042042064206420113,
   triple 0x2468357130241350246135702468135724683571302413502461357246835746 0x2130241350246135710213024135024613570246813571021302413502461357 0x4681357246835746801021302413501021302413501021302413502461357010)
theorem flatSlab0_2496_ok : slice 0 2496 192 = flatSlab0_2496 := by decide +kernel
def flatSlab0_2688 : SixCols :=
  (triple 0x1111111111111111111111111111111111111111111111111111111111111111 0x1111111111111111111111111111111111111111111111111111111111111111 0x1111111111111111111111111111111111111111111111111111111111111111,
   triple 0x4444444444444444444444444444444444444444444444444444444444444444 0x4444444444444444444444444444444444444444444444444444444444444444 0x5555555555555555554444444444444444444444444444444444444444444444,
   triple 0x2222222222222222222211111111111111111111111111110000000000000000 0x5555444444444444444444444444433333333333333333333333322222222222 0x8888888887777777776666666666666666555555555555,
   triple 0x4443333222221111000088776665554444333322221110008887776666555544 0x876655444333222211110000087665544433322221111000088776665554 0x4433333222211110004322110004322110006544332221110000654433222111,
   triple 0x4206420864208642864231315315317531753175317537534204206420642086 0x7531002020420420642064208642011313153153175317531753120204204206 0x2086420864286428640020204201131315310020204204206420113131531531,
   triple 0x2461357024681357246802130241350246135724683574680241350246135702 0x246010213024135024613570246801021302413502461357246802130241350 0x5702468135724683570102130240102130240102130241350246010213024135)
theorem flatSlab0_2688_ok : slice 0 2688 192 = flatSlab0_2688 := by decide +kernel
def flatSlab0_2880 : SixCols :=
  (triple 0x1111111111111111111111111111111111111111111111111111111111111111 0x1111111111111111111111111111111111111111111111111111111111111111 0x1111111111111111111111111111111111111111111111111111111111111111,
   triple 0x5555555555555555555555555555555555555555555555555555555555555555 0x5555555555555555555555555555555555555555555555555555555555555555 0x6666666666666666666666666666666666666666666666665555555555555555,
   triple 0x2222222222222222222222221111111111111111111111111100000000000000 0x6666666655555555555544444444444444444444333333333333333333332222 0x1111111111111111100000000000000000000000000000008888887777776666,
   triple 0x6555444333322221111100008776655544433332222111100088777666555544 0x2211100054332211100076554433322211110000765544333222111100008776 0x4433322221111000088776665554444333322222111100003211003211005433,
   triple 0x420420642064208642086421313153153175317531753175320420420642064 0x2042042011313153153100202042042064206420113131531531753175310202 0x3153175317531753120204204206420642086420864286420020201131310020,
   triple 0x3024135024613570246813571021302413502461357246835713024135024613 0x1302413501021302413501021302413502461357010213024135024613571021 0x2413502461357246802130241350246135702468135724680102130102130102)
theorem flatSlab0_2880_ok : slice 0 2880 192 = flatSlab0_2880 := by decide +kernel
def flatSlab0_3072 : SixCols :=
  (triple 0x1111111111111111111111111111111111111111111111111111111111111111 0x1111111111111111111111111111111111111111111111111111111111111111 0x1111111111111111111111111111111111111111111111111111111111111111,
   triple 0x6666666666666666666666666666666666666666666666666666666666666666 0x7777777777777777777777777777777777777766666666666666666666666666 0x7777777777777777777777777777777777777777777777777777777777777777,
   triple 0x4444444444444444333333333333333322222222222222222222222221111111 0x1111111111000000000000000000000000000088887777666666666555555555 0x6666555555444444444444333333333333222222222222222222221111111111,
   triple 0x6544332221110000654433222111000087665544433322221111000008766554 0x2211110000877665554443333222211111000021002100432211000432211000 0x1100321100543322111000543322111000765544333222111100007655443332,
   triple 0x20204204206420113131531531753100202042042064206420864201131315 0x3175317531020204204206420642086420864200201131002020420113131531 0x2020113131002020420420113131531531002020420420642064201131315315,
   triple 0x102130241350246010213024135024601021302413502461357024680102130 0x3502461357102130241350246135702468135701020102010213024010213024 0x213010213010213024135010213024135010213024135024613570102130241)
theorem flatSlab0_3072_ok : slice 0 3072 192 = flatSlab0_3072 := by decide +kernel
def flatSlab0_3264 : SixCols :=
  (triple 0x1111111111111111111111111111111111111111111111111111111111111111 0x2222222222222222222222222222222222222111111111111111111111111111 0x2222222222222222222222222222222222222222222222222222222222222222,
   triple 0x8888888888888888888888888888888888888888888888888888888888777777 0x888888888888888888888888888 0x0,
   triple 0x3222222222222222211111111111111110000000000000000000000000887766 0x1111111111111000000000000000000000000876666555544444444433333333 0x3333333333333333332222222222222222222222222222111111111111111111,
   triple 0x654433222111000065443322211100008766554443332222111100000101032 0x4443332221100888877776666555444332210002100210043221100043221100 0x4444333322221110008887776666555544443332221100888877776666655554,
   triple 0x1002020420420642011313153153175310020204204206420642086420001100 0x6428648648686753175317531753753757577010020113100202042011313153 0x6420864286428648645315317531753175317537537575642064208642086428,
   triple 0x4010213024135024601021302413502460102130241350246135702468010101 0x4683574685768024613572468357468576878000102010201021302401021302 0x2468135724683574680241350246135724683574685768024613570246813572)
theorem flatSlab0_3264_ok : slice 0 3264 192 = flatSlab0_3264 := by decide +kernel
def flatSlab0_3456 : SixCols :=
  (triple 0x2222222222222222222222222222222222222222222222222222222222222222 0x2222222222222222222222222222222222222222222222222222222222222222 0x2222222222222222222222222222222222222222222222222222222222222222,
   triple 0x0 0x0 0x1111111111111111111111111111111111111111111111111111100000000000,
   triple 0x5555555555555555555554444444444444444444444444444333333333333333 0x8888877777777777777777777777776666666666666666666666665555555555 0x1111111111111111111111111110000000000000000000000000088888888888,
   triple 0x4444333322222111100008877666555444433332222111000888777666655554 0x1000087665544433322221111000008766554443332222111100008877666555 0x7766665555544443333222111008887777666655554443332211065443322211,
   triple 0x6420642086420864286423131531531753175317531753753420420642064208 0x1753100202042042064206420864201131315315317531753175312020420420 0x2064208642086428642864864865317531753175317537537575711313153153,
   triple 0x246135702468135724680213024135024613572468357468024135024613570 0x5024601021302413502461357024680102130241350246135724680213024135 0x4613570246813572468357468571350246135724683574685768701021302413)
theorem flatSlab0_3456_ok : slice 0 3456 192 = flatSlab0_3456 := by decide +kernel
def flatSlab0_3648 : SixCols :=
  (triple 0x2222222222222222222222222222222222222222222222222222222222222222 0x2222222222222222222222222222222222222222222222222222222222222222 0x2222222222222222222222222222222222222222222222222222222222222222,
   triple 0x1111111111111111111111111111111111111111111111111111111111111111 0x1111111111111111111111111111111111111111111111111111111111111111 0x2222222222222222222221111111111111111111111111111111111111111111,
   triple 0x3333333333333333333333333333333222222222222222222222222222211111 0x6666666665555555555555555555555555555444444444444444444444444443 0x8888888888887777777777777777777766666666666,
   triple 0x8777666555544443333322221111000887776665555444433332221110088877 0x2111100008776655544433332222111110000877665554443333222211110008 0x6665555444433322211005433221110007655443332221111000076554433322,
   triple 0x420420642064208642086428642864315315317531753175317537537542064 0x1753175310202042042064206420864208642131315315317531753175317532 0x5317531753175375375751131315315310020204204206420642011313153153,
   triple 0x3024135024613570246813572468357130241350246135724683574685713502 0x5024613571021302413502461357024681357102130241350246135724683571 0x2461357246835746857680102130241350102130241350246135701021302413)
theorem flatSlab0_3648_ok : slice 0 3648 192 = flatSlab0_3648 := by decide +kernel
def flatSlab0_3840 : SixCols :=
  (triple 0x2222222222222222222222222222222222222222222222222222222222222222 0x2222222222222222222222222222222222222222222222222222222222222222 0x2222222222222222222222222222222222222222222222222222222222222222,
   triple 0x2222222222222222222222222222222222222222222222222222222222222222 0x2222222222222222222222222222222222222222222222222222222222222222 0x3332222222222222222222222222222222222222222222222222222222222222,
   triple 0x2222222222222222222222221111111111111111111111111111111110000000 0x5555544444444444444444444444433333333333333333333333333333332222 0x8888888887777777777777777666666666666666655555555555555555555,
   triple 0x6665554444333322221110008887776666555544444333322221110008887776 0x87665544433322221111000088776665554444333322222111100008877 0x1004322110006544332221110000654433222111000087665544433322221111,
   triple 0x5315317531753175317537534204206420642086420864286428648645315317 0x8642011313153153175317531753120204204206420642086420864286423131 0x3751131315310020204204206420113131531531753100202042042064206420,
   triple 0x241350246135724683574680241350246135702468135724683574680241350 0x246801021302413502461357246802130241350246135702468135724680213 0x8570102130240102130241350246010213024135024601021302413502461357)
theorem flatSlab0_3840_ok : slice 0 3840 192 = flatSlab0_3840 := by decide +kernel
def flatSlab0_4032 : SixCols :=
  (triple 0x2222222222222222222222222222222222222222222222222222222222222222 0x2222222222222222222222222222222222222222222222222222222222222222 0x2222222222222222222222222222222222222222222222222222222222222222,
   triple 0x3333333333333333333333333333333333333333333333333333333333333333 0x3333333333333333333333333333333333333333333333333333333333333333 0x4444444444433333333333333333333333333333333333333333333333333333,
   triple 0x2222222111111111111111111111111111111110000000000000000000000000 0x4444444444444444433333333333333333333333333332222222222222222222 0x88888877777777777766666666666655555555555555555555444,
   triple 0x1111000887776665555444433333222211110008877766655554444333322211 0x5443332221111000087766555444333322221111100008776655544433332222 0x3222211100032110054332211100054332211100076554433322211110000765,
   triple 0x7531753204204206420642086420864286428643153153175317531753175375 0x1315315317531753102020420420642064208642086421313153153175317531 0x1753175375311313100202042042011313153153100202042042064206420113,
   triple 0x2468357130241350246135702468135724683571302413502461357246835746 0x2130241350246135710213024135024613570246813571021302413502461357 0x7246835746801021301021302413501021302413501021302413502461357010)
theorem flatSlab0_4032_ok : slice 0 4032 192 = flatSlab0_4032 := by decide +kernel
def flatSlab0_4224 : SixCols :=
  (triple 0x2222222222222222222222222222222222222222222222222222222222222222 0x2222222222222222222222222222222222222222222222222222222222222222 0x2222222222222222222222222222222222222222222222222222222222222222,
   triple 0x4444444444444444444444444444444444444444444444444444444444444444 0x4444444444444444444444444444444444444444444444444444444444444444 0x5555555555555555555555555555555555555555544444444444444444444444,
   triple 0x2222222222222222111111111111111111111111111111100000000000000000 0x5555555555555554444444444444444333333333333333333333333322222222 0x1111111111111110000000000000000000000000088887777777776666666665,
   triple 0x4333222211110000887766655544443333222221111000088776665554444333 0x5443322211100006544332221110000876655444333222211110000087665544 0x3322221111100008776655544433332222111100021004322110004322110006,
   triple 0x1531753175317531202042042064206420864208642864231315315317531753 0x202042042064201131315315317531002020420420642064208642011313153 0x2064208642086421313153153175317531753175311310020204201131315310,
   triple 0x4135024613572468021302413502461357024681357246802130241350246135 0x1021302413502460102130241350246010213024135024613570246801021302 0x4613570246813571021302413502461357246835701020102130240102130240)
theorem flatSlab0_4224_ok : slice 0 4224 192 = flatSlab0_4224 := by decide +kernel
def flatSlab0_4416 : SixCols :=
  (triple 0x2222222222222222222222222222222222222222222222222222222222222222 0x2222222222222222222222222222222222222222222222222222222222222222 0x2222222222222222222222222222222222222222222222222222222222222222,
   triple 0x5555555555555555555555555555555555555555555555555555555555555555 0x6666666666666666666666666666666666666555555555555555555555555555 0x6666666666666666666666666666666666666666666666666666666666666666,
   triple 0x4444444444433333333333333333333222222222222222222221111111111111 0x1111111111111000000000000000000000000887777776666665555555555554 0x6655555555544444444433333333333333332222222222222222111111111111,
   triple 0x4332211100076554433322211110000765544333222111100008776655544433 0x2222111100000876655444333222211110000103211003211005433221110005 0x43221100043221100065443322211100006544332221110000876655444333,
   triple 0x1313153153100202042042064206420113131531531753175310202042042064 0x6420642086420113131531531753175317531110020201131310020204204201 0x3100202042011313153100202042042064201131315315317531002020420420,
   triple 0x1021302413501021302413502461357010213024135024613571021302413502 0x246135702468010213024135024613572468010102130102130102130241350 0x201021302401021302401021302413502460102130241350246010213024135)
theorem flatSlab0_4416_ok : slice 0 4416 192 = flatSlab0_4416 := by decide +kernel
def flatSlab0_4608 : SixCols :=
  (triple 0x2222222222222222222222222222222222222222222222222222222222222222 0x2222222222222222222222222222222222222222222222222222222222222222 0x3333333333333333333333333333333333333333333332222222222222222222,
   triple 0x7777777777777777777777777777777777777777777777777777777776666666 0x8888888888888888888888888888888888888888877777777777777777777777 0x8888888888888888888,
   triple 0x3333322222222222211111111111111111111000000000000000000008777766 0x2222222221111111111111111000000000000000077665555554444443333333 0x1111111111111100000000000000000000000000000007655554444333333333,
   triple 0x1100054332211100076554433322211110000765544333222111100000210021 0x4322110006544332221110000654433222111000010103211003211005433221 0x4444333222110088887777666665555444433322211000021002100432211000,
   triple 0x2042011313153153100202042042064206420113131531531753175311002011 0x1131315310020204204206420113131531531753100110020201131310020204 0x7531753753757564206420864208642864286486486860100201131002020420,
   triple 0x2413501021302413501021302413502461357010213024135024613570010201 0x102130240102130241350246010213024135024601010102130102130102130 0x2468357468576802461357024681357246835746857680001020102010213024)
theorem flatSlab0_4608_ok : slice 0 4608 192 = flatSlab0_4608 := by decide +kernel
def flatSlab0_4800 : SixCols :=
  (triple 0x3333333333333333333333333333333333333333333333333333333333333333 0x3333333333333333333333333333333333333333333333333333333333333333 0x3333333333333333333333333333333333333333333333333333333333333333,
   triple 0x0 0x0 0x1111100000000000000000000000000000000000000000000000000000000000,
   triple 0x3333333333333333322222222222222222222222222222222211111111111111 0x5555555555555555555555444444444444444444444444444444433333333333 0x88888888888888887777777777777777666666666666666666666666655,
   triple 0x4443333222211100088877766665555444443333222211100088877766665555 0x6655444333222211110000887766655544443333222221111000088776665554 0x1110065443322211100006544332221110000876655444333222211110000087,
   triple 0x5317531753175375342042064206420864208642864286486453153175317531 0x3131531531753175317531202042042064206420864208642864231315315317 0x8648600202042042064201131315315317531002020420420642064208642011,
   triple 0x2461357246835746802413502461357024681357246835746802413502461357 0x213024135024613572468021302413502461357024681357246802130241350 0x4685701021302413502460102130241350246010213024135024613570246801)
theorem flatSlab0_4800_ok : slice 0 4800 192 = flatSlab0_4800 := by decide +kernel
def flatSlab0_4992 : SixCols :=
  (triple 0x3333333333333333333333333333333333333333333333333333333333333333 0x3333333333333333333333333333333333333333333333333333333333333333 0x3333333333333333333333333333333333333333333333333333333333333333,
   triple 0x1111111111111111111111111111111111111111111111111111111111111111 0x1111111111111111111111111111111111111111111111111111111111111111 0x1111111111111111111111111111111111111111111111111111111111111111,
   triple 0x2222222221111111111111111111111111111000000000000000000000000000 0x4444444444444443333333333333333333333333322222222222222222222222 0x7777777777766666666666666666666555555555555555555554444444444444,
   triple 0x2211110008877766655554444333322211100888777766665555544443333222 0x3322221111100008776655544433332222111100088777666555544443333322 0x4332211100076554433322211110000765544333222111100008776655544433,
   triple 0x4286428643153153175317531753175375375420642064208642086428642864 0x2064208642086421313153153175317531753175320420420642064208642086 0x1313153153100202042042064206420113131531531753175310202042042064,
   triple 0x5724683571302413502461357246835746857135024613570246813572468357 0x4613570246813571021302413502461357246835713024135024613570246813 0x1021302413501021302413502461357010213024135024613571021302413502)
theorem flatSlab0_4992_ok : slice 0 4992 192 = flatSlab0_4992 := by decide +kernel
def flatSlab0_5184 : SixCols :=
  (triple 0x3333333333333333333333333333333333333333333333333333333333333333 0x3333333333333333333333333333333333333333333333333333333333333333 0x3333333333333333333333333333333333333333333333333333333333333333,
   triple 0x2222222222222222222222222222222222222222222222222221111111111111 0x2222222222222222222222222222222222222222222222222222222222222222 0x2222222222222222222222222222222222222222222222222222222222222222,
   triple 0x1111111111111111110000000000000000000000000000000008888888888887 0x3333333333333333333333322222222222222222222222222222221111111111 0x7777776666666666666666555555555555555544444444444444444444444443,
   triple 0x4444333322221110008887776666555544444333322221110005433221110005 0x7665544433322221111000088776665554444333322222111100008877666555 0x2110006544332221110000654433222111000087665544433322221111000008,
   triple 0x7531753175317537534204206420642086420864286428648640020204204201 0x1313153153175317531753120204204206420642086420864286423131531531 0x1315310020204204206420113131531531753100202042042064206420864201,
   triple 0x246135724683574680241350246135702468135724683574680102130241350 0x1021302413502461357246802130241350246135702468135724680213024135 0x2130240102130241350246010213024135024601021302413502461357024680)
theorem flatSlab0_5184_ok : slice 0 5184 192 = flatSlab0_5184 := by decide +kernel
def flatSlab0_5376 : SixCols :=
  (triple 0x3333333333333333333333333333333333333333333333333333333333333333 0x3333333333333333333333333333333333333333333333333333333333333333 0x3333333333333333333333333333333333333333333333333333333333333333,
   triple 0x3333333333333333333333333333333333333333333333333333222222222222 0x3333333333333333333333333333333333333333333333333333333333333333 0x4444444444444444443333333333333333333333333333333333333333333333,
   triple 0x1111111111111111111100000000000000000000000000000000888888888777 0x4444444444333333333333333333332222222222222222222222222222111111 0x8888887777776666666666665555555555554444444444,
   triple 0x5544433332222111100088777666555544443333322221111000432211000432 0x2211110000765544333222111100008776655544433332222111110000877665 0x4333322222111100003211003211005433221110005433221110007655443332,
   triple 0x3153175317531753175320420420642064208642086428642864002020420113 0x2064206420113131531531753175310202042042064206420864208642131315 0x642086420864286420020201131310020204204201131315315310020204204,
   triple 0x2413502461357246835713024135024613570246813572468357010213024010 0x3502461357010213024135024613571021302413502461357024681357102130 0x6135702468135724680102130102130102130241350102130241350102130241)
theorem flatSlab0_5376_ok : slice 0 5376 192 = flatSlab0_5376 := by decide +kernel
def flatSlab0_5568 : SixCols :=
  (triple 0x3333333333333333333333333333333333333333333333333333333333333333 0x3333333333333333333333333333333333333333333333333333333333333333 0x3333333333333333333333333333333333333333333333333333333333333333,
   triple 0x4444444444444444444444444444444444444444444444444444444444444444 0x5555555544444444444444444444444444444444444444444444444444444444 0x5555555555555555555555555555555555555555555555555555555555555555,
   triple 0x3322222222222222222222222221111111111111111111111110000000000000 0x88887777666666666555555555444444444444444433333333333333 0x3333222222222222222222221111111111111111111100000000000000000000,
   triple 0x87665544433322221111000008766554443332222111100008877666555444 0x1111000021002100432211000432211000654433222111000065443322211100 0x1000765544333222111100007655443332221111000087766555444333322221,
   triple 0x3100202042042064206420864201131315315317531753175312020420420642 0x6420864200201131002020420113131531002020420420642011313153153175 0x1531002020420420642064201131315315317531753102020420420642064208,
   triple 0x4601021302413502461357024680102130241350246135724680213024135024 0x2468135701020102010213024010213024010213024135024601021302413502 0x4135010213024135024613570102130241350246135710213024135024613570)
theorem flatSlab0_5568_ok : slice 0 5568 192 = flatSlab0_5568 := by decide +kernel
def flatSlab0_5760 : SixCols :=
  (triple 0x3333333333333333333333333333333333333333333333333333333333333333 0x3333333333333333333333333333333333333333333333333333333333333333 0x3333333333333333333333333333333333333333333333333333333333333333,
   triple 0x6666666666666666666666666666555555555555555555555555555555555555 0x7777777666666666666666666666666666666666666666666666666666666666 0x8888888888877777777777777777777777777777777777777777777777777777,
   triple 0x1110000000000000000000000000887766666655555544444444444433333333 0x876666555544444444433333333322222222222222221111111111111 0x66554444443333332222222222221111111111110000000000000,
   triple 0x8766554443332222111100000101032110032110054332211100054332211 0x1110000002100210043221100043221100065443322211100006544332221110 0x3222111000010103211003211005433221110005433221110007655443332221,
   triple 0x5310020204204206420642086420001100202011313100202042042011313153 0x4206420010020113100202042011313153100202042042064201131315315317 0x420420642000110020201131310020204204201131315315310020204204206,
   triple 0x2460102130241350246135702468010101021301021301021302413501021302 0x2461357000102010201021302401021302401021302413502460102130241350 0x3024135024601010102130102130102130241350102130241350102130241350)
theorem flatSlab0_5760_ok : slice 0 5760 192 = flatSlab0_5760 := by decide +kernel
def flatSlab0_5952 : SixCols :=
  (triple 0x4444444444444444444444444444444333333333333333333333333333333333 0x4444444444444444444444444444444444444444444444444444444444444444 0x4444444444444444444444444444444444444444444444444444444444444444,
   triple 0x888888888888888888888888888888888 0x0 0x0,
   triple 0x1110000000000000000000000000000654444333322222222211111111100000 0x3333332222222222222222222222222222111111111111111111111111111111 0x5555555555555554444444444444444444444443333333333333333333333333,
   triple 0x8887776666555544443332221100002100210043221100043221100065443 0x1100008877666555444433332222111000888777666655554444433332222111 0x3322221111000008766554443332222111100008877666555444433332222211,
   triple 0x8645315317531753175317537537575010020113100202042011313153100202 0x4286423131531531753175317531753753420420642064208642086428642864 0x2064206420864201131315315317531753175312020420420642064208642086,
   triple 0x4680241350246135724683574685768000102010201021302401021302401021 0x5724680213024135024613572468357468024135024613570246813572468357 0x3502461357024680102130241350246135724680213024135024613570246813)
theorem flatSlab0_5952_ok : slice 0 5952 192 = flatSlab0_5952 := by decide +kernel
def flatSlab0_6144 : SixCols :=
  (triple 0x4444444444444444444444444444444444444444444444444444444444444444 0x4444444444444444444444444444444444444444444444444444444444444444 0x4444444444444444444444444444444444444444444444444444444444444444,
   triple 0x1111111111111000000000000000000000000000000000000000000000000000 0x1111111111111111111111111111111111111111111111111111111111111111 0x1111111111111111111111111111111111111111111111111111111111111111,
   triple 0x888888888777777777777777766666666666666665555555555 0x2222222222222222211111111111111111111111111111111000000000000000 0x5555555444444444444444444443333333333333333333333333333222222222,
   triple 0x4333322211100432211000654433222111000065443322211100008766554443 0x4433332222111100088777666555544443333322221111000887776665555444 0x1110000765544333222111100008776655544433332222111110000877665554,
   triple 0x1753175375375113131531002020420420642011313153153175310020204204 0x3175317531753175320420420642064208642086428642864315315317531753 0x4206420113131531531753175310202042042064206420864208642131315315,
   triple 0x7246835746857010213024010213024135024601021302413502460102130241 0x3502461357246835713024135024613570246813572468357130241350246135 0x2461357010213024135024613571021302413502461357024681357102130241)
theorem flatSlab0_6144_ok : slice 0 6144 192 = flatSlab0_6144 := by decide +kernel
def flatSlab0_6336 : SixCols :=
  (triple 0x4444444444444444444444444444444444444444444444444444444444444444 0x4444444444444444444444444444444444444444444444444444444444444444 0x4444444444444444444444444444444444444444444444444444444444444444,
   triple 0x2222222222222222222221111111111111111111111111111111111111111111 0x2222222222222222222222222222222222222222222222222222222222222222 0x2222222222222222222222222222222222222222222222222222222222222222,
   triple 0x8888887777777777776666666666665555555555555 0x3322222222222222222222222211111111111111111111111111111110000000 0x6666666665555555555555555444444444444444433333333333333333333333,
   triple 0x5554444333322221110003211005433221110005433221110007655443332221 0x87665544433322221111000088776665554444333322222111100008877666 0x4322110006544332221110000654433222111000087665544433322221111000,
   triple 0x5317531753175317537531131310020204204201131315315310020204204206 0x2011313153153175317531753120204204206420642086420864286423131531 0x1131315310020204204206420113131531531753100202042042064206420864,
   triple 0x1350246135724683574680102130102130241350102130241350102130241350 0x6801021302413502461357246802130241350246135702468135724680213024 0x102130240102130241350246010213024135024601021302413502461357024)
theorem flatSlab0_6336_ok : slice 0 6336 192 = flatSlab0_6336 := by decide +kernel
def flatSlab0_6528 : SixCols :=
  (triple 0x4444444444444444444444444444444444444444444444444444444444444444 0x4444444444444444444444444444444444444444444444444444444444444444 0x4444444444444444444444444444444444444444444444444444444444444444,
   triple 0x3333333333333333333333333333333333333333333333333332222222222222 0x3333333333333333333333333333333333333333333333333333333333333333 0x4444444444444444444444444444444444444444444444433333333333333333,
   triple 0x1111111111111111111111111000000000000000000000000008888777777777 0x5555555554444444444443333333333333333333322222222222222222222111 0x1111111111111111111111100000000000000000000000088777777666666555,
   triple 0x6655544433332222111110000877665554443333222211110002100432211000 0x3221110005433221110007655443332221111000076554433322211110000877 0x6655444333222211110000087665544433322221111000010321100321100543,
   triple 0x2042042064206420864208642131315315317531753175317531131002020420 0x204204201131315315310020204204206420642011313153153175317531020 0x2020420420642064208642011313153153175317531753111002020113131002,
   triple 0x1302413502461357024681357102130241350246135724683570102010213024 0x2130241350102130241350102130241350246135701021302413502461357102 0x213024135024613570246801021302413502461357246801010213010213010)
theorem flatSlab0_6528_ok : slice 0 6528 192 = flatSlab0_6528 := by decide +kernel
def flatSlab0_6720 : SixCols :=
  (triple 0x4444444444444444444444444444444444444444444444444444444444444444 0x4444444444444444444444444444444444444444444444444444444444444444 0x4444444444444444444444444444444444444444444444444444444444444444,
   triple 0x5554444444444444444444444444444444444444444444444444444444444444 0x5555555555555555555555555555555555555555555555555555555555555555 0x6666666666666666666666666666666666666666666666666665555555555555,
   triple 0x8777766665555555554444444443333333333333333222222222222222211 0x4443333333333332222222222221111111111111111111100000000000000000 0x4333333333222222222111111111111111100000000000000007766555555444,
   triple 0x210021004322110004322110006544332221110000654433222111000087 0x1005433221110005433221110007655443332221111000076554433322211110 0x432211000432211000654433222111000065443322211100001010321100321,
   triple 0x5311002011310020204201131315310020204204206420113131531531753100 0x1310020204204201131315315310020204204206420642011313153153175317 0x1002020420113131531002020420420642011313153153175310011002020113,
   triple 0x3570010201020102130240102130240102130241350246010213024135024601 0x2130102130241350102130241350102130241350246135701021302413502461 0x2010213024010213024010213024135024601021302413502460101010213010)
theorem flatSlab0_6720_ok : slice 0 6720 192 = flatSlab0_6720 := by decide +kernel
def flatSlab0_6912 : SixCols :=
  (triple 0x4444444444444444444444444444444444444444444444444444444444444444 0x5555555555555555555555555555555555555555555555555554444444444444 0x5555555555555555555555555555555555555555555555555555555555555555,
   triple 0x8888888888888887777777777777777777777777777777777777777666666666 0x8888888888888 0x0,
   triple 0x1111110000000005544333333222222111111111111000000000000765555444 0x1111111111111111110000000000000000000000000000000005433332222111 0x3333333333333333333333322222222222222222222222222222221111111111,
   triple 0x2110004322110001010321100321100543322111000543322111000002100210 0x4444333322221110008887776666555544444333322221110000021002100432 0x7665544433322221111000088776665554444333322222111100008877666555,
   triple 0x204201131315310011002020113131002020420420113131531531010020113 0x7531753175317537534204206420642086420864286428648640100201131002 0x1313153153175317531753120204204206420642086420864286423131531531,
   triple 0x2130240102130240101010213010213010213024135010213024135000102010 0x246135724683574680241350246135702468135724683574680001020102010 0x1021302413502461357246802130241350246135702468135724680213024135)
theorem flatSlab0_6912_ok : slice 0 6912 192 = flatSlab0_6912 := by decide +kernel
def flatSlab0_7104 : SixCols :=
  (triple 0x5555555555555555555555555555555555555555555555555555555555555555 0x5555555555555555555555555555555555555555555555555555555555555555 0x5555555555555555555555555555555555555555555555555555555555555555,
   triple 0x0 0x1111111111111111111111111111111111111111111111111111000000000000 0x1111111111111111111111111111111111111111111111111111111111111111,
   triple 0x7777776666666666666666555555555555555544444444444444444444444443 0x1111111111111111111100000000000000000000000000000000888888888777 0x4444444444333333333333333333332222222222222222222222222222111111,
   triple 0x2110006544332221110000654433222111000087665544433322221111000008 0x5544433332222111100088777666555544443333322221111000432211000432 0x2211110000765544333222111100008776655544433332222111110000877665,
   triple 0x1315310020204204206420113131531531753100202042042064206420864201 0x3153175317531753175320420420642064208642086428642864002020420113 0x2064206420113131531531753175310202042042064206420864208642131315,
   triple 0x2130240102130241350246010213024135024601021302413502461357024680 0x2413502461357246835713024135024613570246813572468357010213024010 0x3502461357010213024135024613571021302413502461357024681357102130)
theorem flatSlab0_7104_ok : slice 0 7104 192 = flatSlab0_7104 := by decide +kernel
def flatSlab0_7296 : SixCols :=
  (triple 0x5555555555555555555555555555555555555555555555555555555555555555 0x5555555555555555555555555555555555555555555555555555555555555555 0x5555555555555555555555555555555555555555555555555555555555555555,
   triple 0x2222222222222222221111111111111111111111111111111111111111111111 0x2222222222222222222222222222222222222222222222222222222222222222 0x3333333322222222222222222222222222222222222222222222222222222222,
   triple 0x8888887777776666666666665555555555554444444444 0x3322222222222222222222222221111111111111111111111110000000000000 0x88887777666666666555555555444444444444444433333333333333,
   triple 0x4333322222111100003211003211005433221110005433221110007655443332 0x87665544433322221111000008766554443332222111100008877666555444 0x1111000021002100432211000432211000654433222111000065443322211100,
   triple 0x642086420864286420020201131310020204204201131315315310020204204 0x3100202042042064206420864201131315315317531753175312020420420642 0x6420864200201131002020420113131531002020420420642011313153153175,
   triple 0x6135702468135724680102130102130102130241350102130241350102130241 0x4601021302413502461357024680102130241350246135724680213024135024 0x2468135701020102010213024010213024010213024135024601021302413502)
theorem flatSlab0_7296_ok : slice 0 7296 192 = flatSlab0_7296 := by decide +kernel
def flatSlab0_7488 : SixCols :=
  (triple 0x5555555555555555555555555555555555555555555555555555555555555555 0x5555555555555555555555555555555555555555555555555555555555555555 0x5555555555555555555555555555555555555555555555555555555555555555,
   triple 0x3333333333333333333333333333333333333333333333333333333333333333 0x4444444444444444444444444444333333333333333333333333333333333333 0x5555555444444444444444444444444444444444444444444444444444444444,
   triple 0x3333222222222222222222221111111111111111111100000000000000000000 0x1110000000000000000000000000887766666655555544444444444433333333 0x876666555544444444433333333322222222222222221111111111111,
   triple 0x1000765544333222111100007655443332221111000087766555444333322221 0x8766554443332222111100000101032110032110054332211100054332211 0x1110000002100210043221100043221100065443322211100006544332221110,
   triple 0x1531002020420420642064201131315315317531753102020420420642064208 0x5310020204204206420642086420001100202011313100202042042011313153 0x4206420010020113100202042011313153100202042042064201131315315317,
   triple 0x4135010213024135024613570102130241350246135710213024135024613570 0x2460102130241350246135702468010101021301021301021302413501021302 0x2461357000102010201021302401021302401021302413502460102130241350)
theorem flatSlab0_7488_ok : slice 0 7488 192 = flatSlab0_7488 := by decide +kernel
def flatSlab0_7680 : SixCols :=
  (triple 0x5555555555555555555555555555555555555555555555555555555555555555 0x5555555555555555555555555555555555555555555555555555555555555555 0x6666666666666666666666666666666666666666666666665555555555555555,
   triple 0x6666666666655555555555555555555555555555555555555555555555555555 0x8887777777777777777777777777777666666666666666666666666666666666 0x8888888888888888,
   triple 0x66554444443333332222222222221111111111110000000000000 0x4433222222111111000000000000654444333322222222211111111100000 0x1111111111111111111100000000000000000000000000004322221111000000,
   triple 0x3222111000010103211003211005433221110005433221110007655443332221 0x1010321100321100543322111000002100210043221100043221100065443 0x4443333222221111000088776665554444333322221110000021002100432211,
   triple 0x420420642000110020201131310020204204201131315315310020204204206 0x4200011002020113131002020420420010020113100202042011313153100202 0x4206420864208642864231315315317531753175317537530100201131002020,
   triple 0x3024135024601010102130102130102130241350102130241350102130241350 0x240101010213010213010213024135000102010201021302401021302401021 0x2461357024681357246802130241350246135724683574680001020102010213)
theorem flatSlab0_7680_ok : slice 0 7680 192 = flatSlab0_7680 := by decide +kernel
def flatSlab0_7872 : SixCols :=
  (triple 0x6666666666666666666666666666666666666666666666666666666666666666 0x6666666666666666666666666666666666666666666666666666666666666666 0x6666666666666666666666666666666666666666666666666666666666666666,
   triple 0x0 0x1111111111111100000000000000000000000000000000000000000000000000 0x1111111111111111111111111111111111111111111111111111111111111111,
   triple 0x4444333333333333333333333333322222222222222222222222211111111111 0x88887777777776666666665555555555555555444444444444 0x3333222222222222222222221111111111111111111111111111000000000000,
   triple 0x876655444333222211110000087665544433322221111000088776665554 0x3332222111100021004322110004322110006544332221110000654433222111 0x765544333222111100008776655544433332222111110000877665554443,
   triple 0x7531002020420420642064208642011313153153175317531753120204204206 0x5317531753175311310020204201131315310020204204206420113131531531 0x6420113131531531753175310202042042064206420864208642131315315317,
   triple 0x246010213024135024613570246801021302413502461357246802130241350 0x2461357246835701020102130240102130240102130241350246010213024135 0x1357010213024135024613571021302413502461357024681357102130241350)
theorem flatSlab0_7872_ok : slice 0 7872 192 = flatSlab0_7872 := by decide +kernel
def flatSlab0_8064 : SixCols :=
  (triple 0x6666666666666666666666666666666666666666666666666666666666666666 0x6666666666666666666666666666666666666666666666666666666666666666 0x6666666666666666666666666666666666666666666666666666666666666666,
   triple 0x2222222222111111111111111111111111111111111111111111111111111111 0x2222222222222222222222222222222222222222222222222222222222222222 0x3333333333333333333333333333332222222222222222222222222222222222,
   triple 0x887777776666665555555555554444444444443333333333333333 0x3333333332222222222222222111111111111111111111111100000000000000 0x1111111111000000000000000000008777766665555555554444444443333333,
   triple 0x2211110000103211003211005433221110005433221110007655443332221111 0x2211100006544332221110000876655444333222211110000087665544433322 0x2211110000765544333222111100000210021004322110004322110006544332,
   triple 0x3175317531110020201131310020204204201131315315310020204204206420 0x2042064201131315315317531002020420420642064208642011313153153175 0x2064206420113131531531753175311002011310020204201131315310020204,
   triple 0x4613572468010102130102130102130241350102130241350102130241350246 0x2413502460102130241350246010213024135024613570246801021302413502 0x3502461357010213024135024613570010201020102130240102130240102130)
theorem flatSlab0_8064_ok : slice 0 8064 192 = flatSlab0_8064 := by decide +kernel
def flatSlab0_8256 : SixCols :=
  (triple 0x6666666666666666666666666666666666666666666666666666666666666666 0x6666666666666666666666666666666666666666666666666666666666666666 0x6666666666666666666666666666666666666666666666666666666666666666,
   triple 0x4444444444444433333333333333333333333333333333333333333333333333 0x5555555555555555554444444444444444444444444444444444444444444444 0x7777777777777766666666666666666666666666665555555555555555555555,
   triple 0x77665555554444443333333333332222222222221111111111 0x1111110000000000007655554444333333333222222222111111111111111100 0x2211111100000054333322221111111110000000005544333333222222111111,
   triple 0x4433222111000010103211003211005433221110005433221110007655443332 0x1110005433221110000021002100432211000432211000654433222111000065 0x1032110032110000210021004322110004322110001010321100321100543322,
   triple 0x3131531531753100110020201131310020204204201131315315310020204204 0x4204201131315315310100201131002020420113131531002020420420642011 0x1100202011313101002011310020204201131315310011002020113131002020,
   triple 0x213024135024601010102130102130102130241350102130241350102130241 0x241350102130241350001020102010213024010213024010213024135024601 0x101021301021300010201020102130240102130240101010213010213010213)
theorem flatSlab0_8256_ok : slice 0 8256 192 = flatSlab0_8256 := by decide +kernel
def flatSlab0_8448 : SixCols :=
  (triple 0x7777777777777777777777777777777777777777777777777777666666666666 0x7777777777777777777777777777777777777777777777777777777777777777 0x7777777777777777777777777777777777777777777777777777777777777777,
   triple 0x888888888877 0x0 0x1111111111111111111111111111111111111111110000000000000000000000,
   triple 0x1111111111111111111110000000000000000000000000000000321111000033 0x5555444444444444444433333333333333332222222222222222222222222111 0x1111111111111100000000000000000000000000008888777766666666655555,
   triple 0x6554443332222111100008877666555444433332222211110000002100210010 0x1000654433222111000065443322211100008766554443332222111100000876 0x3332221111000087766555444333322221111100002100210043221100043221,
   triple 0x1315315317531753175312020420420642064208642086428642010020113100 0x1531002020420420642011313153153175310020204204206420642086420113 0x5315317531753102020420420642064208642086420020113100202042011313,
   triple 0x2130241350246135724680213024135024613570246813572468000102010201 0x3024010213024135024601021302413502460102130241350246135702468010 0x241350246135710213024135024613570246813570102010201021302401021)
theorem flatSlab0_8448_ok : slice 0 8448 192 = flatSlab0_8448 := by decide +kernel
def flatSlab0_8640 : SixCols :=
  (triple 0x7777777777777777777777777777777777777777777777777777777777777777 0x7777777777777777777777777777777777777777777777777777777777777777 0x7777777777777777777777777777777777777777777777777777777777777777,
   triple 0x1111111111111111111111111111111111111111111111111111111111111111 0x2222222222222222222222222222222222222222222222222222222222222211 0x3333333333333333333333333333333333333333322222222222222222222222,
   triple 0x7766666655555544444444444433333333333322222222222222222222111111 0x3333322222222222222221111111111111111000000000000000000000000088 0x2222222221111111111110000000000000000000087666655554444444443333,
   triple 0x1032110032110054332211100054332211100076554433322211110000765544 0x1100065443322211100006544332221110000876655444333222211110000010 0x3221110005433221110007655443332221111000000210021004322110004322,
   triple 0x1100202011313100202042042011313153153100202042042064206420113131 0x3153100202042042064201131315315317531002020420420642064208642000 0x204204201131315315310020204204206420642001002011310020204201131,
   triple 0x101021301021301021302413501021302413501021302413502461357010213 0x1302401021302413502460102130241350246010213024135024613570246801 0x2130241350102130241350102130241350246135700010201020102130240102)
theorem flatSlab0_8640_ok : slice 0 8640 192 = flatSlab0_8640 := by decide +kernel
def flatSlab0_8832 : SixCols :=
  (triple 0x7777777777777777777777777777777777777777777777777777777777777777 0x8877777777777777777777777777777777777777777777777777777777777777 0x8888888888888888888888888888888888888888888888888888888888888888,
   triple 0x5444444444444444444444444444444444444444444443333333333333333333 0x88888877777777776666666666666666666555555555555555555555555555 0x0,
   triple 0x654444333322222222211111111100000000000000006655444444333333222 0x21000022110000004322221111000000000443322222211111100000000000 0x3222222222222222211111111111111111111111110000000000000000000000,
   triple 0x2100210043221100043221100065443322211100001010321100321100543 0x210010103211000021002100432211000101032110032110054332211100 0x654433222111000087665544433322221111000008766554443332222111100,
   triple 0x10020113100202042011313153100202042042064200011002020113131002 0x3101002000110020200100201131002020420001100202011313100202042042 0x113131531531753100202042042064206420864201131315315317531753175,
   triple 0x5000102010201021302401021302401021302413502460101010213010213010 0x6800010201010102130001020102010213024010101021301021301021302413 0x6010213024135024601021302413502461357024680102130241350246135724)
theorem flatSlab0_8832_ok : slice 0 8832 192 = flatSlab0_8832 := by decide +kernel
def flatSlab0_9024 : SixCols :=
  (triple 0x8888888888888888888888888888888888888888888888888888888888888888 0x8888888888888888888888888888888888888888888888888888888888888888 0x8888888888888888888888888888888888888888888888888888888888888888,
   triple 0x1111111111111111111111000000000000000000000000000000000000000000 0x2222221111111111111111111111111111111111111111111111111111111111 0x3333333333222222222222222222222222222222222222222222222222222222,
   triple 0x1100000000000000000000877776666555555555444444444333333333333333 0x7766555555444444333333333333222222222222111111111111111111 0x765555444433333333322222222211111111111111110000000000,
   triple 0x76554433322211110000021002100432211000432211000654433222111000 0x1100001010321100321100543322111000543322111000765544333222111100 0x3322111000002100210043221100043221100065443322211100006544332221,
   triple 0x2011313153153175317531100201131002020420113131531002020420420642 0x3175310011002020113131002020420420113131531531002020420420642064 0x3131531531010020113100202042011313153100202042042064201131315315,
   triple 0x5701021302413502461357001020102010213024010213024010213024135024 0x3502460101010213010213010213024135010213024135010213024135024613 0x213024135000102010201021302401021302401021302413502460102130241)
theorem flatSlab0_9024_ok : slice 0 9024 192 = flatSlab0_9024 := by decide +kernel
def flatSlab0_9216 : SixCols :=
  (triple 0x8888888888888888888888888888888888888888888888888888888888888888 0x88888888888888888888888888 0x0,
   triple 0x5555554444444444444444444444444444333333333333333333333333333333 0x88777766666666665555555555 0x0,
   triple 0x5433332222111111111000000000554433333322222211111111111100 0x10110032111100003322111111 0x0,
   triple 0x3211000021002100432211000432211000101032110032110054332211100054 0x101000210021001010321100 0x0,
   triple 0x1131310100201131002020420113131531001100202011313100202042042011 0x1001101002011310011002020 0x0,
   triple 0x102130001020102010213024010213024010101021301021301021302413501 0x10100010201020101010213 0x0)
theorem flatSlab0_9216_ok : slice 0 9216 90 = flatSlab0_9216 := by decide +kernel
def flatCols0_192_576 : SixCols := merge 192 flatSlab0_192 flatSlab0_384
theorem flatCols0_192_576_ok : slice 0 192 384 = flatCols0_192_576 :=
  combine (a:=192) (n:=192) (m:=192) flatSlab0_192_ok flatSlab0_384_ok
def flatCols0_0_576 : SixCols := merge 192 flatSlab0_0 flatCols0_192_576
theorem flatCols0_0_576_ok : slice 0 0 576 = flatCols0_0_576 :=
  combine (a:=0) (n:=192) (m:=384) flatSlab0_0_ok flatCols0_192_576_ok
def flatCols0_768_1152 : SixCols := merge 192 flatSlab0_768 flatSlab0_960
theorem flatCols0_768_1152_ok : slice 0 768 384 = flatCols0_768_1152 :=
  combine (a:=768) (n:=192) (m:=192) flatSlab0_768_ok flatSlab0_960_ok
def flatCols0_576_1152 : SixCols := merge 192 flatSlab0_576 flatCols0_768_1152
theorem flatCols0_576_1152_ok : slice 0 576 576 = flatCols0_576_1152 :=
  combine (a:=576) (n:=192) (m:=384) flatSlab0_576_ok flatCols0_768_1152_ok
def flatCols0_0_1152 : SixCols := merge 576 flatCols0_0_576 flatCols0_576_1152
theorem flatCols0_0_1152_ok : slice 0 0 1152 = flatCols0_0_1152 :=
  combine (a:=0) (n:=576) (m:=576) flatCols0_0_576_ok flatCols0_576_1152_ok
def flatCols0_1344_1728 : SixCols := merge 192 flatSlab0_1344 flatSlab0_1536
theorem flatCols0_1344_1728_ok : slice 0 1344 384 = flatCols0_1344_1728 :=
  combine (a:=1344) (n:=192) (m:=192) flatSlab0_1344_ok flatSlab0_1536_ok
def flatCols0_1152_1728 : SixCols := merge 192 flatSlab0_1152 flatCols0_1344_1728
theorem flatCols0_1152_1728_ok : slice 0 1152 576 = flatCols0_1152_1728 :=
  combine (a:=1152) (n:=192) (m:=384) flatSlab0_1152_ok flatCols0_1344_1728_ok
def flatCols0_1920_2304 : SixCols := merge 192 flatSlab0_1920 flatSlab0_2112
theorem flatCols0_1920_2304_ok : slice 0 1920 384 = flatCols0_1920_2304 :=
  combine (a:=1920) (n:=192) (m:=192) flatSlab0_1920_ok flatSlab0_2112_ok
def flatCols0_1728_2304 : SixCols := merge 192 flatSlab0_1728 flatCols0_1920_2304
theorem flatCols0_1728_2304_ok : slice 0 1728 576 = flatCols0_1728_2304 :=
  combine (a:=1728) (n:=192) (m:=384) flatSlab0_1728_ok flatCols0_1920_2304_ok
def flatCols0_1152_2304 : SixCols := merge 576 flatCols0_1152_1728 flatCols0_1728_2304
theorem flatCols0_1152_2304_ok : slice 0 1152 1152 = flatCols0_1152_2304 :=
  combine (a:=1152) (n:=576) (m:=576) flatCols0_1152_1728_ok flatCols0_1728_2304_ok
def flatCols0_0_2304 : SixCols := merge 1152 flatCols0_0_1152 flatCols0_1152_2304
theorem flatCols0_0_2304_ok : slice 0 0 2304 = flatCols0_0_2304 :=
  combine (a:=0) (n:=1152) (m:=1152) flatCols0_0_1152_ok flatCols0_1152_2304_ok
def flatCols0_2496_2880 : SixCols := merge 192 flatSlab0_2496 flatSlab0_2688
theorem flatCols0_2496_2880_ok : slice 0 2496 384 = flatCols0_2496_2880 :=
  combine (a:=2496) (n:=192) (m:=192) flatSlab0_2496_ok flatSlab0_2688_ok
def flatCols0_2304_2880 : SixCols := merge 192 flatSlab0_2304 flatCols0_2496_2880
theorem flatCols0_2304_2880_ok : slice 0 2304 576 = flatCols0_2304_2880 :=
  combine (a:=2304) (n:=192) (m:=384) flatSlab0_2304_ok flatCols0_2496_2880_ok
def flatCols0_3072_3456 : SixCols := merge 192 flatSlab0_3072 flatSlab0_3264
theorem flatCols0_3072_3456_ok : slice 0 3072 384 = flatCols0_3072_3456 :=
  combine (a:=3072) (n:=192) (m:=192) flatSlab0_3072_ok flatSlab0_3264_ok
def flatCols0_2880_3456 : SixCols := merge 192 flatSlab0_2880 flatCols0_3072_3456
theorem flatCols0_2880_3456_ok : slice 0 2880 576 = flatCols0_2880_3456 :=
  combine (a:=2880) (n:=192) (m:=384) flatSlab0_2880_ok flatCols0_3072_3456_ok
def flatCols0_2304_3456 : SixCols := merge 576 flatCols0_2304_2880 flatCols0_2880_3456
theorem flatCols0_2304_3456_ok : slice 0 2304 1152 = flatCols0_2304_3456 :=
  combine (a:=2304) (n:=576) (m:=576) flatCols0_2304_2880_ok flatCols0_2880_3456_ok
def flatCols0_3648_4032 : SixCols := merge 192 flatSlab0_3648 flatSlab0_3840
theorem flatCols0_3648_4032_ok : slice 0 3648 384 = flatCols0_3648_4032 :=
  combine (a:=3648) (n:=192) (m:=192) flatSlab0_3648_ok flatSlab0_3840_ok
def flatCols0_3456_4032 : SixCols := merge 192 flatSlab0_3456 flatCols0_3648_4032
theorem flatCols0_3456_4032_ok : slice 0 3456 576 = flatCols0_3456_4032 :=
  combine (a:=3456) (n:=192) (m:=384) flatSlab0_3456_ok flatCols0_3648_4032_ok
def flatCols0_4224_4608 : SixCols := merge 192 flatSlab0_4224 flatSlab0_4416
theorem flatCols0_4224_4608_ok : slice 0 4224 384 = flatCols0_4224_4608 :=
  combine (a:=4224) (n:=192) (m:=192) flatSlab0_4224_ok flatSlab0_4416_ok
def flatCols0_4032_4608 : SixCols := merge 192 flatSlab0_4032 flatCols0_4224_4608
theorem flatCols0_4032_4608_ok : slice 0 4032 576 = flatCols0_4032_4608 :=
  combine (a:=4032) (n:=192) (m:=384) flatSlab0_4032_ok flatCols0_4224_4608_ok
def flatCols0_3456_4608 : SixCols := merge 576 flatCols0_3456_4032 flatCols0_4032_4608
theorem flatCols0_3456_4608_ok : slice 0 3456 1152 = flatCols0_3456_4608 :=
  combine (a:=3456) (n:=576) (m:=576) flatCols0_3456_4032_ok flatCols0_4032_4608_ok
def flatCols0_2304_4608 : SixCols := merge 1152 flatCols0_2304_3456 flatCols0_3456_4608
theorem flatCols0_2304_4608_ok : slice 0 2304 2304 = flatCols0_2304_4608 :=
  combine (a:=2304) (n:=1152) (m:=1152) flatCols0_2304_3456_ok flatCols0_3456_4608_ok
def flatCols0_0_4608 : SixCols := merge 2304 flatCols0_0_2304 flatCols0_2304_4608
theorem flatCols0_0_4608_ok : slice 0 0 4608 = flatCols0_0_4608 :=
  combine (a:=0) (n:=2304) (m:=2304) flatCols0_0_2304_ok flatCols0_2304_4608_ok
def flatCols0_4800_5184 : SixCols := merge 192 flatSlab0_4800 flatSlab0_4992
theorem flatCols0_4800_5184_ok : slice 0 4800 384 = flatCols0_4800_5184 :=
  combine (a:=4800) (n:=192) (m:=192) flatSlab0_4800_ok flatSlab0_4992_ok
def flatCols0_4608_5184 : SixCols := merge 192 flatSlab0_4608 flatCols0_4800_5184
theorem flatCols0_4608_5184_ok : slice 0 4608 576 = flatCols0_4608_5184 :=
  combine (a:=4608) (n:=192) (m:=384) flatSlab0_4608_ok flatCols0_4800_5184_ok
def flatCols0_5376_5760 : SixCols := merge 192 flatSlab0_5376 flatSlab0_5568
theorem flatCols0_5376_5760_ok : slice 0 5376 384 = flatCols0_5376_5760 :=
  combine (a:=5376) (n:=192) (m:=192) flatSlab0_5376_ok flatSlab0_5568_ok
def flatCols0_5184_5760 : SixCols := merge 192 flatSlab0_5184 flatCols0_5376_5760
theorem flatCols0_5184_5760_ok : slice 0 5184 576 = flatCols0_5184_5760 :=
  combine (a:=5184) (n:=192) (m:=384) flatSlab0_5184_ok flatCols0_5376_5760_ok
def flatCols0_4608_5760 : SixCols := merge 576 flatCols0_4608_5184 flatCols0_5184_5760
theorem flatCols0_4608_5760_ok : slice 0 4608 1152 = flatCols0_4608_5760 :=
  combine (a:=4608) (n:=576) (m:=576) flatCols0_4608_5184_ok flatCols0_5184_5760_ok
def flatCols0_5952_6336 : SixCols := merge 192 flatSlab0_5952 flatSlab0_6144
theorem flatCols0_5952_6336_ok : slice 0 5952 384 = flatCols0_5952_6336 :=
  combine (a:=5952) (n:=192) (m:=192) flatSlab0_5952_ok flatSlab0_6144_ok
def flatCols0_5760_6336 : SixCols := merge 192 flatSlab0_5760 flatCols0_5952_6336
theorem flatCols0_5760_6336_ok : slice 0 5760 576 = flatCols0_5760_6336 :=
  combine (a:=5760) (n:=192) (m:=384) flatSlab0_5760_ok flatCols0_5952_6336_ok
def flatCols0_6528_6912 : SixCols := merge 192 flatSlab0_6528 flatSlab0_6720
theorem flatCols0_6528_6912_ok : slice 0 6528 384 = flatCols0_6528_6912 :=
  combine (a:=6528) (n:=192) (m:=192) flatSlab0_6528_ok flatSlab0_6720_ok
def flatCols0_6336_6912 : SixCols := merge 192 flatSlab0_6336 flatCols0_6528_6912
theorem flatCols0_6336_6912_ok : slice 0 6336 576 = flatCols0_6336_6912 :=
  combine (a:=6336) (n:=192) (m:=384) flatSlab0_6336_ok flatCols0_6528_6912_ok
def flatCols0_5760_6912 : SixCols := merge 576 flatCols0_5760_6336 flatCols0_6336_6912
theorem flatCols0_5760_6912_ok : slice 0 5760 1152 = flatCols0_5760_6912 :=
  combine (a:=5760) (n:=576) (m:=576) flatCols0_5760_6336_ok flatCols0_6336_6912_ok
def flatCols0_4608_6912 : SixCols := merge 1152 flatCols0_4608_5760 flatCols0_5760_6912
theorem flatCols0_4608_6912_ok : slice 0 4608 2304 = flatCols0_4608_6912 :=
  combine (a:=4608) (n:=1152) (m:=1152) flatCols0_4608_5760_ok flatCols0_5760_6912_ok
def flatCols0_7104_7488 : SixCols := merge 192 flatSlab0_7104 flatSlab0_7296
theorem flatCols0_7104_7488_ok : slice 0 7104 384 = flatCols0_7104_7488 :=
  combine (a:=7104) (n:=192) (m:=192) flatSlab0_7104_ok flatSlab0_7296_ok
def flatCols0_6912_7488 : SixCols := merge 192 flatSlab0_6912 flatCols0_7104_7488
theorem flatCols0_6912_7488_ok : slice 0 6912 576 = flatCols0_6912_7488 :=
  combine (a:=6912) (n:=192) (m:=384) flatSlab0_6912_ok flatCols0_7104_7488_ok
def flatCols0_7680_8064 : SixCols := merge 192 flatSlab0_7680 flatSlab0_7872
theorem flatCols0_7680_8064_ok : slice 0 7680 384 = flatCols0_7680_8064 :=
  combine (a:=7680) (n:=192) (m:=192) flatSlab0_7680_ok flatSlab0_7872_ok
def flatCols0_7488_8064 : SixCols := merge 192 flatSlab0_7488 flatCols0_7680_8064
theorem flatCols0_7488_8064_ok : slice 0 7488 576 = flatCols0_7488_8064 :=
  combine (a:=7488) (n:=192) (m:=384) flatSlab0_7488_ok flatCols0_7680_8064_ok
def flatCols0_6912_8064 : SixCols := merge 576 flatCols0_6912_7488 flatCols0_7488_8064
theorem flatCols0_6912_8064_ok : slice 0 6912 1152 = flatCols0_6912_8064 :=
  combine (a:=6912) (n:=576) (m:=576) flatCols0_6912_7488_ok flatCols0_7488_8064_ok
def flatCols0_8256_8640 : SixCols := merge 192 flatSlab0_8256 flatSlab0_8448
theorem flatCols0_8256_8640_ok : slice 0 8256 384 = flatCols0_8256_8640 :=
  combine (a:=8256) (n:=192) (m:=192) flatSlab0_8256_ok flatSlab0_8448_ok
def flatCols0_8064_8640 : SixCols := merge 192 flatSlab0_8064 flatCols0_8256_8640
theorem flatCols0_8064_8640_ok : slice 0 8064 576 = flatCols0_8064_8640 :=
  combine (a:=8064) (n:=192) (m:=384) flatSlab0_8064_ok flatCols0_8256_8640_ok
def flatCols0_8640_9024 : SixCols := merge 192 flatSlab0_8640 flatSlab0_8832
theorem flatCols0_8640_9024_ok : slice 0 8640 384 = flatCols0_8640_9024 :=
  combine (a:=8640) (n:=192) (m:=192) flatSlab0_8640_ok flatSlab0_8832_ok
def flatCols0_9024_9306 : SixCols := merge 192 flatSlab0_9024 flatSlab0_9216
theorem flatCols0_9024_9306_ok : slice 0 9024 282 = flatCols0_9024_9306 :=
  combine (a:=9024) (n:=192) (m:=90) flatSlab0_9024_ok flatSlab0_9216_ok
def flatCols0_8640_9306 : SixCols := merge 384 flatCols0_8640_9024 flatCols0_9024_9306
theorem flatCols0_8640_9306_ok : slice 0 8640 666 = flatCols0_8640_9306 :=
  combine (a:=8640) (n:=384) (m:=282) flatCols0_8640_9024_ok flatCols0_9024_9306_ok
def flatCols0_8064_9306 : SixCols := merge 576 flatCols0_8064_8640 flatCols0_8640_9306
theorem flatCols0_8064_9306_ok : slice 0 8064 1242 = flatCols0_8064_9306 :=
  combine (a:=8064) (n:=576) (m:=666) flatCols0_8064_8640_ok flatCols0_8640_9306_ok
def flatCols0_6912_9306 : SixCols := merge 1152 flatCols0_6912_8064 flatCols0_8064_9306
theorem flatCols0_6912_9306_ok : slice 0 6912 2394 = flatCols0_6912_9306 :=
  combine (a:=6912) (n:=1152) (m:=1242) flatCols0_6912_8064_ok flatCols0_8064_9306_ok
def flatCols0_4608_9306 : SixCols := merge 2304 flatCols0_4608_6912 flatCols0_6912_9306
theorem flatCols0_4608_9306_ok : slice 0 4608 4698 = flatCols0_4608_9306 :=
  combine (a:=4608) (n:=2304) (m:=2394) flatCols0_4608_6912_ok flatCols0_6912_9306_ok
def flatCols0_0_9306 : SixCols := merge 4608 flatCols0_0_4608 flatCols0_4608_9306
theorem flatCols0_0_9306_ok : slice 0 0 9306 = flatCols0_0_9306 :=
  combine (a:=0) (n:=4608) (m:=4698) flatCols0_0_4608_ok flatCols0_4608_9306_ok

end
end A156.G2.ClipBridge.Pop.Crown
end
end

