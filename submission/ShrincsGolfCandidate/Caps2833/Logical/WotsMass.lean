import ShrincsGolfCandidate.Caps2833.Logical.Digits
import ShrincsGolfCandidate.Caps2833.Security.Intervals
import ShrincsGolfCandidate.Caps2833.Logical.Honest
import ShrincsGolfCandidate.Caps2833.Logical.Count
import ShrincsGolfCandidate.Caps2833.Logical.BlockDeadline

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.Logical.WotsMass
open ShrincsGolf
set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem div_bin (v n t : Nat) (hn : 0<n) :
  v/n=t ↔ t*n≤v ∧ v<(t+1)*n := by
  have low := Nat.le_div_iff_mul_le hn (x:=t) (y:=v)
  have high : v/n<t+1 ↔ v<(t+1)*n := Nat.div_lt_iff_lt_mul hn
  omega

def accepts (s : Layer) (target : Nat) (x : Dig) : Bool :=
  match readRank s (project 112 x) with | none=>false | some (t,_)=>decide (t=target)

theorem accept_iff (r : Bool) (l : Fin 4) (target : Nat) (inside : target<(params r l.val).divisor) (x : Dig) :
   let s:=params r l.val
   accepts s target x=true ↔ 1+target*s.words ≤ project 112 x ∧ project 112 x < 1+target*s.words+s.words := by
  dsimp only
  let s:=params r l.val
  let v:=project 112 x
  have hw : 0<s.words := (layerFacts r l).2.1
  have edge : (target+1)*s.words ≤ s.words*s.divisor :=
    Nat.mul_comm s.divisor s.words ▸ Nat.mul_le_mul_right s.words (show target+1≤s.divisor from inside)
  change accepts s target x=true ↔ 1+target*s.words≤v ∧ v<1+target*s.words+s.words
  unfold accepts readRank
  change (match (if v=0 ∨ s.words*s.divisor<v then none else some ((v-1)/s.words,(v-1)%s.words)) with
        | none=>false | some (t,_)=>decide (t=target))=true ↔ _
  by_cases z : v=0 ∨ s.words*s.divisor<v
  · simp only [if_pos z,Bool.false_eq_true,false_iff];rw [Nat.add_mul,one_mul] at edge;omega
  · simp only [if_neg z,decide_eq_true_eq,div_bin _ _ _ hw,Nat.add_mul,one_mul];omega

def hits (r : Bool) (l : Fin 4) (t : Nat) := Finset.univ.filter (fun x : Dig=>accepts (params r l.val) t x=true)

theorem cardinal_lower (r : Bool) (l : Fin 4) (t : Nat) (inside : t<(params r l.val).divisor) :
  65536*(params r l.val).words*(2^128/36079) ≤ (hits r l t).card := by
  let s:=params r l.val
  have valid : 1+t*s.words+s.words ≤ Security.Projection.cap false := by
    have bound : (t+1)*s.words ≤ s.divisor*s.words := Nat.mul_le_mul_right s.words inside
    have cap : s.words*s.divisor<MerkleSize := (layerFacts r l).2.2.2.2.2.2.1
    rw [Nat.add_mul,one_mul,Nat.mul_comm s.divisor s.words] at bound
    change _≤MerkleSize;omega
  have eq : hits r l t=Security.Projection.interval false (1+t*s.words) s.words := by
    ext x;simpa [hits,Security.Projection.interval,Security.Projection.project,Security.Projection.lowRadix,project,s] using
        (accept_iff r l t inside x)
  rw [eq];exact (Security.Projection.interval_bounds false (1+t*s.words) s.words valid).1

#print axioms accept_iff
#print axioms cardinal_lower
end ShrincsGolfCandidate.Caps2833.Logical.WotsMass
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical.ReadLaw
open ShrincsGolf
set_option autoImplicit false
set_option maxHeartbeats 1500000

def target (h : Hash) (sk : SecretKey) (p : Position) (l : Fin 4) :=
  ((authWith h (start h sk) p l)[0]?.getD 0) % (params (route p) l.val).divisor

def reads {A : Type} (accept : A→Bool) : {n : Nat} → (Fin n→A) → Nat
 | 0,_=>0
 | _+1,f=>if accept (f 0) then 1 else reads accept (fun i=>f i.succ)+1

theorem powered {A : Type} (R : ℚ) (accept : A→Bool) (n : Nat) (f : Fin n→A) :
    R^(reads accept f)=ScanMoment.scan R (fun x=>if accept x then some 1 else none) 1 f := by
  induction n with
  | zero=>simp [reads,ScanMoment.scan]
  | succ n ih=>
    cases h : accept (f 0) <;> simp [reads,ScanMoment.scan,h,pow_succ,ih,mul_comm]

theorem selected' (h : Hash) (p : Position) (l : Fin 4) (ch : Dig) (t i : Nat) :
 selected h p l ch t i =
  (if WotsMass.accepts (params (route p) l.val) t (h (digestQuery l.val (leafId p l) (treeId p l) i ch))
   then some i else none) := by
  have eq (w : Option (Nat×Nat)) :
    (match w with | some (a,_)=>if a=t then some i else none | none=>none) =
    (if (match w with | none=>false | some (a,_)=>decide (a=t)) then some i else none) := by
    rcases w with _|⟨a,b⟩
    · rfl
    · by_cases e:a=t <;> simp [e]
  exact eq (answerAt h p l ch i)

def used (n start : Nat) (v : Option Nat) := (v.map (fun k=>k+1-start)).getD n

theorem steps {A : Type} (answer : Nat → A) (accept : A→Bool) (n s : Nat) :
 used n s (firstSome (fun i=>if accept (answer i) then some i else none) n s)=
  reads accept (fun j : Fin n=>answer (s+j.val)) := by
  induction n generalizing s with
  | zero=>rfl
  | succ n ih=>
    let test:=fun i=>if accept (answer i) then some i else none
    let tape:=fun j : Fin (n+1)=>answer (s+j.val)
    have head : accept (tape 0)=accept (answer s) := by simp [tape]
    have tail : (fun i : Fin n=>tape i.succ)=(fun i=>answer (s+1+i.val)) := by
       funext i;apply congrArg answer;dsimp [tape];omega
    change used (n+1) s (firstSome test (n+1) s) = reads accept tape
    rw [firstSome,reads]
    by_cases hit : accept (answer s)=true
    · have htest : test s=some s := by simp [test,hit]
      rw [htest,if_pos (head.trans hit)];simp [used]
    · have htest : test s=none := by simp [test,hit]
      rw [htest,if_neg (fun yes=>hit (head.symm.trans yes)),tail,←ih (s+1)]
      dsimp only [test]
      cases y : firstSome (fun i=>if accept (answer i) then some i else none) n (s+1) with
      | none=>rfl
      | some k=>
        obtain ⟨i,lo,_,good,_⟩:=firstSome_hit _ _ _ y
        by_cases hit : accept (answer i) <;> simp [hit] at good
        simp [used];omega

theorem actual (h : Hash) (sk : SecretKey) (p : Position) (l : Fin 4) (ch : Dig) :
 wotsReads h sk p l ch =
  reads (WotsMass.accepts (params (route p) l.val) (target h sk p l))
  (fun j : Fin ((params (route p) l.val).block*183) =>
       h (digestQuery l.val (leafId p l) (treeId p l) j.val ch)) := by
  cases au : authWith h (start h sk) p l with
  | nil=>
    have hsize:=authWith_size h (start h sk) p l
    have hpos:=(layerFacts (route p) l).2.2.2.1
    rw [au] at hsize;simp only [List.length_nil] at hsize;omega
  | cons a xs=>
    let n:=(params (route p) l.val).block*183
    let t:=a%(params (route p) l.val).divisor
    have eq:=actual_attempt h (start h sk) p l ch a xs au
    have sel : selected h p l ch t=(fun i=>if WotsMass.accepts (params (route p) l.val) t (h (digestQuery l.val (leafId p l) (treeId p l) i ch)) then some i else none) := funext (selected' h p l ch t)
    change (signOpening h (start h sk) p l ch).map Opening.counter=firstSome (selected h p l ch t) n 0 at eq
    rw [sel] at eq
    have s:=steps (fun i=>h (digestQuery l.val (leafId p l) (treeId p l) i ch))
      (WotsMass.accepts (params (route p) l.val) t) n 0
    have zt : (fun j : Fin n=>h (digestQuery l.val (leafId p l) (treeId p l) (0+j.val) ch)) =
              (fun j : Fin n=>h (digestQuery l.val (leafId p l) (treeId p l) j.val ch)) := by
       funext j;rw [Nat.zero_add]
    rw [zt] at s
    have tr : target h sk p l=t := by simp [target,au,t]
    rw [tr,←s,←eq]
    cases o : signOpening h (start h sk) p l ch <;> simp [wotsReads,used,o,n]

#print axioms actual
#print axioms powered
end ShrincsGolfCandidate.Caps2833.Logical.ReadLaw
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical.BlockReads
open ShrincsGolf
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem none_iff {A : Type} (f : Nat→Option A) (n i : Nat) :
 firstSome f n i = none ↔ ∀ j : Nat, i ≤ j → j < i + n → f j = none := by
   induction n generalizing i with
   | zero=>simp [firstSome] <;> omega
   | succ n ih=>
     rw [firstSome]
     cases h:f i with
     | none=>
       rw [ih]
       constructor
       · intro H j lo hi;by_cases eq:j=i
         · simpa only [eq] using h
         · exact H j (by omega) (by omega)
       · exact fun H j lo hi=>H j (by omega) (by omega)
     | some v=>
       simp only [reduceCtorEq,false_iff]
       intro all
       have := all i (by omega) (by omega)
       simp [h] at this

theorem count_ge (test : Nat→Bool) (block n j : Nat) (live : 0<block) (inside : j≤n) :
 j ≤ ((firstSome (fun i=>if test i then some i else none) (block*n) 0).map (fun c=>c/block)).getD n ↔
 ∀i,i<j*block→test i=false := by
   let f:=fun i=>if test i then some i else none
   have stop:j*block≤block*n:=by simpa [Nat.mul_comm] using Nat.mul_le_mul_right block inside
   cases seen:firstSome f (block*n) 0 with
   | none=>
     have all:=(none_iff f (block*n) 0).mp seen
     have fixes (i : Nat) (hi : i<j*block) : test i=false := by
       have v:=all i (Nat.zero_le _) (by omega)
       by_cases h:test i=true <;> simp [f,h] at *
     simpa only [show firstSome (fun i=>if test i then some i else none) (block*n) 0=none from seen,Option.map_none,Option.getD_none] using (iff_of_true inside fixes)
   | some c=>
     obtain ⟨i,_,bound,good,before⟩:=firstSome_hit f (block*n) 0 seen
     by_cases h:test i=true
     · simp [f,h] at good
       subst c
       simp only [Option.map_some,Option.getD_some,Nat.le_div_iff_mul_le live]
       constructor
       · intro lo k small
         have v:=before k (by omega) (by omega)
         by_cases z:test k=true <;> simp [f,z] at *
       · intro b
         by_contra ng
         have := b i (by omega);simp [h] at this
     · simp [f,h] at good

theorem leading {A : Type} (g : A→Bool) (n j : Nat) (inside : j≤n) (v : Fin n→A) :
 j≤BlockDeadline.misses g v ↔ ∀i : Fin n,i.val<j→g (v i)=false := by
   induction n generalizing j with
   | zero=>
     have equality : j=0 := by omega
     subst j
     simp [BlockDeadline.misses]
   | succ n ih=>
     cases j with
     | zero=>simp
     | succ j=>
       rw [BlockDeadline.misses,Fin.forall_fin_succ]
       cases h:g (v 0) with
       | true=>simp [h]
       | false=>simpa [h] using ih j (by omega) (fun k=>v k.succ)

def hitBlock {A : Type} (g : A→Bool) (B : Nat) (cells : Fin B→A) : Bool :=
 (List.finRange B).any (fun j=>g (cells j))

theorem missBlock {A : Type} (g : A→Bool) (B : Nat) (cells : Fin B→A) :
 hitBlock g B cells=false ↔ ∀i,g (cells i)=false := by simp [hitBlock]

def cell (B : Nat) (i : Fin 183) (j : Fin B) : Fin (B*183) :=
 ⟨i.val*B+j.val,by have b:=Nat.mul_le_mul_right B (show i.val+1≤183 from i.isLt);rw [Nat.add_mul,one_mul,Nat.mul_comm 183 B] at b;have h:=j.isLt;omega⟩

theorem grouped {A : Type} (test : A→Bool) (B : Nat) (live : 0<B) (f : Nat→A) :
 ((firstSome (fun i=>if test (f i) then some i else none) (B*183) 0).map (fun i=>i/B)).getD 183=
   BlockDeadline.misses (hitBlock test B) (fun i j=>f (cell B i j).val) := by
  let left:=((firstSome (fun i=>if test (f i) then some i else none) (B*183) 0).map (fun i=>i/B)).getD 183
  let right:=BlockDeadline.misses (hitBlock test B) (fun i j=>f (cell B i j).val)
  have eql (k : Nat) (hk:k≤183) : k≤left↔k≤right := by
    rw [show (k≤left)↔_ from count_ge (fun i=>test (f i)) B 183 k live hk,show (k≤right)↔_ from leading _ 183 k hk _]
    constructor
    · intro before i cut;rw [missBlock];intro j
      have b:=Nat.mul_le_mul_right B cut
      rw [Nat.succ_mul] at b
      exact before _ (show i.val*B+j.val<k*B by have h:=j.isLt;omega)
    · intro all x small
      have q:x/B<k:=(Nat.div_lt_iff_lt_mul live).mpr small
      let i:Fin 183:=⟨x/B,by omega⟩
      let j:Fin B:=⟨x%B,Nat.mod_lt _ live⟩
      have value:=(missBlock test B _).mp (all i q) j
      change test (f ((x/B)*B+x%B))=false at value
      rwa [Nat.mul_comm (x/B) B,Nat.div_add_mod] at value
  have maxR {n : Nat} {C : Type} (g : C→Bool) (t : Fin n→C) : BlockDeadline.misses g t≤n := by
     induction n with
     | zero=>rfl
     | succ n ih=>rw [BlockDeadline.misses];split <;> first | omega | exact Nat.succ_le_succ (ih _)
  have maxL : left≤183 := by
     cases found:firstSome (fun i=>if test (f i) then some i else none) (B*183) 0 with
     | none=>simp [left,found]
     | some x=>
       obtain ⟨i,_,small,good,_⟩:=firstSome_hit _ _ _ found
       by_cases h:test (f i)=true <;> simp [h] at good
       subst x
       have q:i/B<183:=(Nat.div_lt_iff_lt_mul live).mpr (by simpa [Nat.mul_comm] using small)
       simp [left,found,q.le]
  exact Nat.le_antisymm ((eql left maxL).mp le_rfl) ((eql right (maxR _ _)).mpr le_rfl)

#print axioms grouped
end ShrincsGolfCandidate.Caps2833.Logical.BlockReads
end
