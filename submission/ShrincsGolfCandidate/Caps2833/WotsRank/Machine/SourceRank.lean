import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.Cell

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine
open Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The suffix directory, count, and variable-width limbs used by the two ELFs. -/
def filePrefix (op : Bool) (layer col m : Nat) : Nat :=
  let off:=offsetsFor op
  let get:=readSmall (chunkFor op)
  let rid:= get (off.link+2*(23*layer+col)) 16
  let addr:=off.desc+24*rid
  let mass:=get (addr+4) 16
  let width:=get (addr+6) 16
  let total:=get (addr+8) 64+2^64*get (addr+16) 64
  readHalf (fun i=>readValue (chunkFor op) (get addr 32+4*width*i) width) mass total m

def fileCap (op : Bool) (layer col : Nat) :=
  readSmall (chunkFor op) ((offsetsFor op).cap+4*(23*layer+col)) 32

def fileWeight (op : Bool) (layer col mass d : Nat) :=
  filePrefix op layer col mass-filePrefix op layer col (mass-d)

abbrev Column (op : Bool) (l j cap : Nat) (tail : List Nat) :=
  ∃ x : Desc, Header op x ∧ Linked op l j cap x ∧ Cells op x ∧ x.t.Spec tail

theorem column_cap {op : Bool} {l j cap : Nat} {tail : List Nat} (ok : Column op l j cap tail) :
    fileCap op l j=cap := by obtain ⟨_,_,⟨_,c⟩,_,_⟩:=ok; exact c

theorem column_prefix {op : Bool} {l j cap : Nat} {tail : List Nat}
    (ok : Column op l j cap tail) (m : Nat) :
    filePrefix op l j m=weightBefore (ways tail) (m+1) := by
  obtain ⟨x,⟨h0,h1,h2,h3⟩,⟨link,_⟩,cells,spec⟩:=ok
  simp only [filePrefix,link,h0,h1,h2,h3,←spec.beforeEq,HalfTable.before,readHalf]
  split
  · rfl
  · split
    · rw [cells ⟨_,by omega⟩]
    · exact cells ⟨_,by omega⟩

theorem column_weight {op : Bool} {l j cap mass d : Nat} {tail : List Nat}
    (ok : Column op l j cap tail) (bound : d≤mass) :
    fileWeight op l j mass d = weightBefore (fun i=>ways tail (mass-i)) d := by
  simp only [fileWeight,column_prefix ok,←reversed_left (ways tail) mass d (by omega),
    show mass-d+1=mass+1-d by omega]

theorem search_agrees {p q : Nat → Nat} (r fuel lo hi : Nat)
    (eq : ∀ i, lo≤ i → i≤hi → p i=q i) : search p r fuel lo hi=search q r fuel lo hi := by
  induction fuel generalizing lo hi with
  | zero => rfl
  | succ k ih =>
    simp only [search]
    split
    next h =>
      let m := (lo+hi+1)/2
      have b : lo<m ∧ m≤hi := by dsimp [m]; omega
      rw [eq m (by omega) b.2]
      split
      · apply ih; intro i a z; apply eq i (by omega) z
      · apply ih; intro i a z; apply eq i a (by omega)
    next => rfl

def fileDigits (op : Bool) (l : Nat) (j m r : Nat) : Nat → List Nat
  | 0 => []
  | 1 => [m]
  | n+2 =>
    let p:=fileWeight op l j m
    let d:=search p r 7 0 (min (fileCap op l j) m)
    d::fileDigits op l (j+1) (m-d) (r-p d) (n+1)

def Columns (op : Bool) (l j : Nat) : List Nat → Prop
  | [] => True
  | c::cs => Column op l j c cs ∧ Columns op l (j+1) cs

theorem file_digits_eq {op : Bool} (l : Nat) (caps : List Nat) (j m r : Nat)
    (columns : Columns op l j caps) (capBound : ∀ c ∈ caps, c<2^7)
    (inside : r<ways caps m) : fileDigits op l j m r caps.length=unrank 7 caps m r := by
  induction caps generalizing j m r with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil =>
      obtain ⟨_,len,sum⟩:=unrank_valid 7 [c] m r capBound inside
      change [m]=unrank 7 [c] m r
      generalize h : unrank 7 [c] m r=ds at len sum ⊢
      cases ds with
      | nil => simp at len
      | cons x xs =>
        cases xs <;> simp_all
    | cons h t =>
      let tail:=h::t
      let p:=weightBefore (fun i=> ways tail (m-i))
      let d:=search p r 7 0 (min c m)
      have cc := columns.1
      have wd : ∀ i, i≤min c m → fileWeight op l j m i=p i := by
        intro i hi; exact column_weight cc (by omega)
      have ds : search (fileWeight op l j m) r 7 0 (min c m)=d :=
        search_agrees _ _ _ _ (fun i _ h => wd i h)
      have bound : min c m<2^7 := Nat.lt_of_le_of_lt (Nat.min_le_left ..) (capBound c (by simp))
      obtain ⟨_,le,left,right⟩:=search_interval p r 7 0 (min c m) (Nat.zero_le _) (by simpa using bound) (Nat.zero_le _) inside
      change d≤min c m at le
      change p d≤r at left
      change r<p d+ways tail (m-d) at right
      change _ :: fileDigits op l (j+1) _ _ (t.length+1) = d :: unrank 7 tail (m-d) (r-p d)
      rw [column_cap cc,ds,wd d le]
      congr 1
      exact ih (j+1) _ _ columns.2 (fun n hn=>capBound n (List.mem_cons_of_mem _ hn)) (by change r-p d<ways tail (m-d); omega)

#print axioms file_digits_eq
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine
open Memory
set_option autoImplicit false
structure LiveColumn (op : Bool) (l j cap : Nat) (tail : List Nat) where
  row : Desc
  rid : row.id<124
  safe : SafeDesc row
  capBound : cap<128
  header : Header op row
  linked : Linked op l j cap row
  cells : Cells op row
  spec : row.t.Spec tail
def LiveColumns (op : Bool) (l : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | j, cap::tail => Nonempty (LiveColumn op l j cap tail) ∧ LiveColumns op l (j+1) tail
theorem single_digit (m r cap : Nat) (small : cap<128) (inside : r<ways [cap] m) :
    unrank 7 [cap] m r=[m] ∧ m≤cap := by
  obtain ⟨v,n,s⟩:=unrank_valid 7 [cap] m r (by intro c h;simp at h;omega) inside
  generalize eq : unrank 7 [cap] m r=digits at *
  cases digits with
  | nil => simp at n
  | cons d rest =>
    simp only [List.length_cons,List.length_nil,Nat.add_left_cancel_iff,Nat.add_right_cancel_iff] at n
    have e : rest=[] := List.length_eq_zero_iff.mp (by omega)
    subst rest;simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at s
    subst d;exact ⟨rfl,v.1⟩
#print axioms single_digit
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine
end
