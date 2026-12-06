import ShrincsGolfCandidate.F5_2871.SecTransfer
import ShrincsGolfCandidate.Caps2833.Security.SaltPrice

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.Security.CoinTable
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

theorem ignore {A B:Type} (p:ProbComp A) (q:ProbComp B) :
   𝒮[p >>= fun _=>q]=𝒮[q] := by
   apply evalSPMF_ext
   intro b
   rw [probOutput_bind_const,probFailure_eq_zero,tsub_zero,one_mul]

/-- Independently fill a finite set of coordinates. A coordinate not on the
list keeps its initial value. The list is only an order for drawing the coins. -/
def fill {I X:Type} [DecidableEq I] (g:I→ProbComp X) (base:I→X) : List I→ProbComp (I→X)
 | []=>pure base
 | j::js=>do
   let x←g j
   fill g (Function.update base j x) js

theorem coordinate {I X Y:Type} [DecidableEq I] (g:I→ProbComp X) (base:I→X) (ids:List I)
    (i:I) (f:X→ProbComp Y) :
    𝒮[fill g base ids >>= fun t=>f (t i)]=
      𝒮[if i∈ids then g i >>= f else f (base i)] := by
   induction ids generalizing base with
   | nil=>simp [fill]
   | cons j js ih=>
      rw [fill,bind_assoc]
      by_cases was:i∈js
      · rw [if_pos (List.mem_cons_of_mem _ was)]
        calc
         _ = 𝒮[g j >>= fun _=>g i >>= f] := evalSPMF_bind_congr' _ fun x=>by
              simpa only [was,if_true] using ih (Function.update base j x)
         _ = _ := ignore _ _
      · by_cases eq:i=j
        · subst j
          rw [if_pos (List.mem_cons_self ..)]
          apply evalSPMF_bind_congr' _
          intro x
          simpa only [was,if_false,Function.update_self] using ih (Function.update base i x)
        · rw [if_neg (by simp only [List.mem_cons,eq,was,or_self];exact id)]
          calc
           _ = 𝒮[g j >>= fun _=>f (base i)] := evalSPMF_bind_congr' _ fun x=>by
                 simpa only [was,if_false,Function.update_of_ne eq] using ih (Function.update base j x)
           _ = _ := ignore _ _

def all {I X:Type} [Fintype I] [DecidableEq I] [Inhabited X] (g:I→ProbComp X) :
    ProbComp (I→X) := fill g (fun _=>default) Finset.univ.toList

theorem project {I X Y:Type} [Fintype I] [DecidableEq I] [Inhabited X]
    (g:I→ProbComp X) (i:I) (k:X→ProbComp Y) :
    𝒮[all g >>= fun t=>k (t i)]=𝒮[g i >>= k] := by
   simpa only [all,Finset.mem_toList,Finset.mem_univ,if_true] using
      coordinate g (fun _=>default) Finset.univ.toList i k

#print axioms project
end
end ShrincsGolfCandidate.Caps2833.Security.CoinTable
end

section

namespace ShrincsGolfCandidate.Caps2833.Security.PacketHybrid
open ShrincsGolf OracleComp F5Caps2833.OracleSites F5Caps2833.PublicOracle
open F5Caps2833.UniformPackets F5Caps2833.PacketGame F5Caps2833.PacketLaw F5Caps2837.PrivateGroup
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
noncomputable section

private def enclosed {A B : Type} [Fintype A] [DecidableEq B] (f : A→B) (extra : Finset B) :
    {d : Finset B // extra ⊆ d ∧ ∀ a, f a ∈ d} :=
  ⟨extra ∪ Finset.univ.image f,Finset.subset_union_left,fun a=>
      Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_univ a))⟩

private def atPoint (z : Key×Point) := F5Caps2833.OracleSites.query z.1 z.2
def domain (extra : Finset Query) : Finset Query := (enclosed atPoint extra).val

theorem private_mem (extra : Finset Query) (s : Key) (x : Point) :
    F5Caps2833.OracleSites.query s x ∈ domain extra :=
  (enclosed atPoint extra).property.2 (s,x)

theorem footprint_mem {A : Type} (p : OracleComp World A) :
    F5_2871.SecTransfer.footprint p ⊆ domain (F5_2871.SecTransfer.footprint p) :=
  (enclosed atPoint _).property.1

abbrev Pieces := (p : Packet)→Fin (2^padding (shape p)) × Data (shape p)

def pieces : (Point→Digest) ≃ Pieces :=
   regroup.trans (Equiv.piCongrRight (fun p=>(tape (shape p)).trans unpack))

variable (D : Finset Query) (inc : ∀ s x, F5Caps2833.OracleSites.query s x∈D)

def small (s : Key) : Point ↪ D :=
  ⟨fun x=>⟨F5Caps2833.OracleSites.query s x,inc s x⟩,fun _ _ eq=>(query_inj (congrArg Subtype.val eq)).2⟩

abbrev Off (s : Key) := {q : D // q ∉ Set.range (small D inc s)}

def decompose (s : Key) : (D→Digest) ≃ Pieces × (Off D inc s → Digest) :=
   (splitOracle (small D inc s)).trans (Equiv.prodCongr pieces (Equiv.refl _))

def extend (t : D→Digest) : Hash := fun q=>if h : q∈D then BitVec.ofFin (t ⟨q,h⟩) else 0

def restrict (h : Hash) : D→Digest := fun q=>(h q.val).toFin

theorem restrict_extend (t : D→Digest) : restrict D (extend D t)=t := by
  funext d;simp [restrict,extend,d.property]

theorem get_pieces (s : Key) (h : Hash) :
    (decompose D inc s (restrict D h)).1=(split s (fun q=>(h q).toFin)).1 := rfl

theorem off_free (s : Key) (q : Off D inc s) : ∀ x:Point,F5Caps2833.OracleSites.query s x≠q.val.val := by
   intro x eq
   exact q.property ⟨x,Subtype.ext eq⟩

theorem mask_split (s : Key) (h : Hash) (pad : Pads) (w : Worlds) :
    decompose D inc s (restrict D (masked h s pad w))=
      (fun p=>(pad p,(w p).1),(decompose D inc s (restrict D h)).2) := by
   apply Prod.ext
   · rw [get_pieces]
     exact congrArg Prod.fst ((split s).apply_symm_apply
       (fun p=>(pad p,(w p).1),fun q=>(h q.val).toFin))
   · funext q
     change ((masked h s pad w) q.val.val).toFin=(h q.val.val).toFin
     exact congrArg BitVec.toFin (outside h s pad w q.val.val (off_free D inc s q)).symm

theorem mask_extend (s : Key) (t : D→Digest) (pad : Pads) (w : Worlds) :
    extend D ((decompose D inc s).symm (fun p=>(pad p,(w p).1),(decompose D inc s t).2))=
      masked (extend D t) s pad w := by
   have e:=mask_split D inc s (extend D t) pad w
   rw [restrict_extend] at e
   have r:= (decompose D inc s).symm_apply_eq.mpr e.symm
   rw [r]
   funext q
   by_cases valid:q∈D
   · simp [extend,restrict,valid]
   · have free : ∀ x:Point,F5Caps2833.OracleSites.query s x≠q :=
       fun x eq=>valid (eq ▸ inc s x)
     rw [←outside (extend D t) s pad w q free]
     simp [extend,valid]

#print axioms mask_extend
end
end ShrincsGolfCandidate.Caps2833.Security.PacketHybrid
end

section

namespace ShrincsGolfCandidate.Caps2833.Security.PacketHybrid
open ShrincsGolf OracleComp F5Caps2833.OracleSites F5Caps2833.PublicOracle
open F5Caps2833.UniformPackets F5Caps2833.PacketGame F5Caps2833.PacketLaw F5Caps2837.PrivateGroup
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.style.haveILetI false
noncomputable section

theorem mean_prod {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → ℚ) :
   mean (fun v:X×Y=>f v.1 v.2) = mean (fun x=>mean (f x)) := by
   simp only [mean,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,←Finset.sum_div,div_div]
   rw [mul_comm (Fintype.card X:ℚ)]

theorem mean_fst {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y] (f : X → ℚ) :
   mean (fun v:X×Y=>f v.1) = mean f := by
   rw [mean_prod (fun x _=>f x)];simp only [mean_const]

theorem replace_piece {V P R : Type} [Fintype V] [Fintype P] [Fintype R] [Nonempty P]
    (e : V ≃ P×R) (f : V→ℚ) :
    mean f=mean (fun v=>mean (fun p=>f (e.symm (p,(e v).2)))) := by
   let k (p:P) (r:R) := f (e.symm (p,r))
   calc
    _ = mean (fun z:P×R=>f (e.symm z)) := (mean_equiv e.symm f).symm
    _ = mean (fun p=>mean (k p)) := mean_prod k
    _ = mean (fun r=>mean (fun p=>k p r)) := commute k
    _ = mean (fun z:P×R=>mean (fun p=>k p z.2)) := (mean_snd _).symm
    _ = _ := (mean_equiv e _).symm

def splitPieces : Pieces ≃ Pads × FullTable where
  toFun x:=(fun p=>(x p).1,fun p=>(x p).2)
  invFun v p:=(v.1 p,v.2 p)
  left_inv _:=rfl
  right_inv _:=rfl

theorem average_parts (f : Pieces→ℚ) :
    mean f=mean (fun pad:Pads=>mean (fun w:Worlds=>f (fun p=>(pad p,(w p).1)))) := by
   classical
   letI : Fintype FullTable := Fintype.ofInjective (fun (t:FullTable)=>(fun p=>(t p,zero p) : Worlds))
     (fun a b e=>funext (fun p=>congrArg Prod.fst (congrFun e p)))
   letI : Nonempty Family:=⟨zero⟩
   calc
    _ = mean (fun v:Pads×FullTable=>f (splitPieces.symm v)) := (mean_equiv splitPieces.symm f).symm
    _ = mean (fun pad:Pads=>mean (fun t:FullTable=>f (fun p=>(pad p,t p)))) := mean_prod (fun (pad:Pads) (t:FullTable)=>f (fun p=>(pad p,t p)))
    _ = _ := by
      congr 1;funext pad
      let g (t:FullTable):=f (fun p=>(pad p,t p))
      calc
       mean g = mean (fun z:FullTable×Family=>g z.1) := (mean_fst g).symm
       _ = _ := (mean_equiv unpackWorlds (fun z=>g z.1)).symm

variable (D : Finset Query) (inc : ∀ s x,F5Caps2833.OracleSites.query s x∈D)

def assignedReal (s : Key) (t : D→Digest) : Family :=
   fun p=>draw (zero p) (((decompose D inc s t).1 p).2)

theorem redraw {A : Type} (s : Key) (prog : Family → OracleComp HashSpec A) (success : A→Bool) :
    mean (fun t:D→Digest=>indicator (success (evalWithAnswerFn (extend D t) (prog (assignedReal D inc s t))))) =
    mean (fun t:D→Digest=>mean (fun pad:Pads=>mean (fun w:Worlds=>indicator
      (success (evalWithAnswerFn (masked (extend D t) s pad w) (prog (fun p=>draw (zero p) (w p).1))))))) := by
   classical
   let f (t:D→Digest) := indicator (success (evalWithAnswerFn (extend D t) (prog (assignedReal D inc s t))))
   letI : Nonempty Pieces:=⟨fun p=>(⟨0,Nat.two_pow_pos _⟩,(oneWorld (shape p)).1)⟩
   change mean f=_
   rw [replace_piece (decompose D inc s) f]
   congr 1;funext t
   rw [average_parts]
   congr 1;funext pad
   congr 1;funext w
   change indicator (success (evalWithAnswerFn (extend D _) (prog (fun p=>draw (zero p) (((decompose D inc s _).1 p).2)))))=_
   rw [mask_extend,(decompose D inc s).apply_symm_apply]

/-- At every finite eager domain that contains the private packet addresses, the
true uniform oracle with its actual SHA-derived labels is bounded by the same
uniform public oracle with an independent uniform family, the cost of probing
eligible private cells, and the single packet rounding invoice. -/
theorem finite_price {A : Type} (prog : Family→OracleComp HashSpec A) (success : A→Bool) :
    mean (fun s:Key=>mean (fun t:D→Digest=>indicator (success (evalWithAnswerFn (extend D t) (prog (assignedReal D inc s t)))))) ≤
    mean (fun t:D→Digest=>avg (fun labels:Family=>success (evalWithAnswerFn (extend D t) (prog labels)))+
      mean (fun labels:Family=>(SecretRead.probes (SecretRead.reads (extend D t) (prog labels))).length/(2:ℚ)^128)) + invoice := by
   classical
   simp_rw [redraw D inc _ prog success]
   rw [commute]
   calc
    _ = mean (fun t:D→Digest=>mean (fun pad:Pads=>mean (fun s:Key=>avg (fun w:Worlds=>
      success (evalWithAnswerFn (masked (extend D t) s pad w) (prog (fun p=>draw (zero p) (w p).1))))))) := by
       apply congrArg (fun k : (D→Digest)→ℚ=>mean k)
       funext t
       exact commute (fun (s:Key) (pad:Pads)=>avg (fun w:Worlds=>
         success (evalWithAnswerFn (masked (extend D t) s pad w) (prog (fun p=>draw (zero p) (w p).1)))))
    _ ≤ mean (fun t:D→Digest=>mean (fun _:Pads=>
      avg (fun labels:Family=>success (evalWithAnswerFn (extend D t) (prog labels)))+
      mean (fun labels:Family=>(SecretRead.probes (SecretRead.reads (extend D t) (prog labels))).length/(2:ℚ)^128)+invoice)) :=
        mean_le _ _ (fun t=>mean_le _ _ (fun pad=>independent _ pad prog success))
    _ = _ := by simp only [mean_const,mean_add]

#print axioms finite_price
end
end ShrincsGolfCandidate.Caps2833.Security.PacketHybrid
end
