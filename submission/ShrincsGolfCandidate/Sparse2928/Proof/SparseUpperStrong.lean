import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperRawWord

namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SparseBlindGame V3.SecCodec PublicVerify PublicSign
open _root_.Sparse2928.Digits
set_option maxHeartbeats 25000
set_option maxRecDepth 8500

def SingleRow (h : Hash) (sk : SecretKey) (p : Wire.Decoded) (l : Fin 4) (ix : Nat) : Prop :=
  ∃ v d,signedQuery h sk l (BitVec.ofNat 64 (ix/2^htH l)) (ix%2^htH l)=some (activeWord p l ix v) ∧
    readDigits l (wordAnswer h p l ix v)=some d ∧
    fromWire p l=genuine h sk l (BitVec.ofNat 64 (ix/2^htH l)) (ix%2^htH l) d

theorem single_at (h : Hash) (sk : SecretKey) (p : Wire.Decoded) (t : SampleTape.Fields) (x : Node129)
    (rows : CanonicalRows h sk p t x 4) (l : Fin 4) : SingleRow h sk p l (rowIx t.1 l) := by
  obtain ⟨v,_,first,d,hit,opening⟩:=rows l l.isLt
  exact ⟨v,d,first,hit,opening⟩

private theorem counter_at (p p' : Wire.Decoded) (l : Fin 4) (ix : Nat) (x x' : Node129)
    (same : activeWord p l ix x=activeWord p' l ix x') : counter p l=counter p' l :=
  (ctr_root_injective l (BitVec.ofNat 64 (ix/2^htH l)) (ix%2^htH l) (counter p l) (counter p' l)
    (flatten x) (flatten x') (counter_small p l) (counter_small p' l) same).1

private theorem same_word {α β : Type} (f : α → β) {x y : α} {z : Option α} (hx : z=some x) (hy : z=some y) :
    f x=f y := congrArg f (Option.some.inj (hx.symm.trans hy))

private theorem shared_digit {α β : Type} (f : α → Option β) {x x' : α} {y y' : β}
    (eq : x=x') (a : f x=some y) (b : f x'=some y') : y=y' :=
  Option.some.inj (a.symm.trans ((congrArg f eq).trans b))

private def hashAt (h : Hash) (q : Query) : BitVec 256 := h q

private theorem answer_active (h : Hash) (p : Wire.Decoded) (l : Fin 4) (ix : Nat) (v : Node129) :
    @Eq (BitVec 256) (wordAnswer h p l ix v) (hashAt h (activeWord p l ix v)) := rfl

private theorem same_answer (h : Hash) (p p' : Wire.Decoded) (l : Fin 4) (ix : Nat) (v v' : Node129)
    (eq : activeWord p l ix v=activeWord p' l ix v') :
    @Eq (BitVec 256) (wordAnswer h p l ix v) (wordAnswer h p' l ix v') :=
  @Eq.trans (BitVec 256) _ _ _ (answer_active h p l ix v)
    (@Eq.trans (BitVec 256) _ _ _ (@congrArg Query (BitVec 256) _ _ (hashAt h) eq)
      (@Eq.symm (BitVec 256) _ _ (answer_active h p' l ix v')))

private theorem shared_opening {α β : Type} (f : α→β) {d d' : α} {o o' : β}
    (a : o=f d) (same : d=d') (b : o'=f d') : o=o' := a.trans ((congrArg f same).trans b.symm)

private theorem same_query {α : Type} {x y : α} {o : Option α} (a : o=some x) (b : o=some y) : x=y :=
  Option.some.inj (a.symm.trans b)

private theorem witness_unique (h : Hash) (sk : SecretKey) (p p' : Wire.Decoded) (l : Fin 4) (ix : Nat)
    (v v' : Node129) (d d' : Fin (htL l) → Nat)
    (hq : activeWord p l ix v=activeWord p' l ix v')
    (hit : readDigits l (wordAnswer h p l ix v)=some d)
    (hit' : readDigits l (wordAnswer h p' l ix v')=some d')
    (a : fromWire p l=genuine h sk l (BitVec.ofNat 64 (ix/2^htH l)) (ix%2^htH l) d)
    (b : fromWire p' l=genuine h sk l (BitVec.ofNat 64 (ix/2^htH l)) (ix%2^htH l) d') :
    counter p l=counter p' l ∧ fromWire p l=fromWire p' l :=
  ⟨counter_at p p' l ix v v' hq,shared_opening
    (genuine h sk l (BitVec.ofNat 64 (ix/2^htH l)) (ix%2^htH l)) a
    (shared_digit (readDigits l) (same_answer h p p' l ix v v' hq) hit hit') b⟩

theorem single_unique (h : Hash) (sk : SecretKey) (p p' : Wire.Decoded) (l : Fin 4) (ix : Nat)
    (a : SingleRow h sk p l ix) (b : SingleRow h sk p' l ix) :
    counter p l=counter p' l ∧ fromWire p l=fromWire p' l := by
  obtain ⟨v,d,first,hit,opening⟩:=a
  obtain ⟨v',d',other,hit',opening'⟩:=b
  exact witness_unique h sk p p' l ix v v' d d' (same_query first other) hit hit' opening opening'

theorem canonical_rows_unique (h : Hash) (sk : SecretKey) (p p' : Wire.Decoded) (t t' : SampleTape.Fields)
    (x x' : Node129) (a : CanonicalRows h sk p t x 4) (b : CanonicalRows h sk p' t' x' 4)
    (pos : t.1=t'.1) (l : Fin 4) :
    counter p l=counter p' l ∧ fromWire p l=fromWire p' l := by
  have ix : rowIx t.1 l=rowIx t'.1 l := congrArg (fun v=>rowIx v l) pos
  exact single_unique h sk p p' l _ (single_at h sk p t x a l) (ix ▸ single_at h sk p' t' x' b l)

theorem in_row : ∀ j : Fin 180, 60≤j.val →
    ∃ l : Fin 4, (∃ k : Fin (htL l),j.val=htStart l+k.val) ∨
      ∃ k : Fin (htH l),j.val=htStart l+htL l+k.val := by
  intro j lo
  have row (l : Fin 4) (a : htStart l≤j.val) (b : j.val<htStart l+htL l+htH l) :
      (∃ k : Fin (htL l),j.val=htStart l+k.val) ∨ ∃ k : Fin (htH l),j.val=htStart l+htL l+k.val := by
    by_cases inside:j.val<htStart l+htL l
    · exact Or.inl ⟨⟨j.val-htStart l,by omega⟩,by dsimp only;omega⟩
    · exact Or.inr ⟨⟨j.val-(htStart l+htL l),by omega⟩,by dsimp only;omega⟩
  by_cases a:j.val<90
  · exact ⟨0,row 0 lo a⟩
  by_cases b:j.val<120
  · exact ⟨1,row 1 (by change 90≤j.val;omega) b⟩
  by_cases c:j.val<152
  · exact ⟨2,row 2 (by change 120≤j.val;omega) c⟩
  exact ⟨3,row 3 (by change 152≤j.val;omega) j.isLt⟩

theorem same_node (p p' : Wire.Decoded) (rows : ∀ l,fromWire p l=fromWire p' l)
    (before : ∀ j : Fin 180,j.val<60→p.nodes j=p'.nodes j) : p.nodes=p'.nodes := by
  funext j
  by_cases low:j.val<60
  · exact before j low
  · obtain ⟨l,⟨k,idx⟩|⟨k,idx⟩⟩:=in_row j (by omega)
    · have eq:=congrArg (fun o : Opening l=>o.values k) (rows l)
      have index:j=⟨htStart l+k.val,by have:=htEnd l;omega⟩:=Fin.ext idx
      rw [index];exact eq
    · have eq:=congrArg (fun o : Opening l=>o.path k) (rows l)
      have index:j=⟨htStart l+htL l+k.val,by have:=htEnd l;omega⟩:=Fin.ext idx
      rw [index];exact eq

theorem wire_unique (h : Hash) (sk : SecretKey) (p p' : Wire.Decoded) (t t' : SampleTape.Fields)
    (x x' : Node129) (a : CanonicalRows h sk p t x 4) (b : CanonicalRows h sk p' t' x' 4)
    (pos : t.1=t'.1) (nonce : p.nonce=p'.nonce) (retry : p.forest=p'.forest)
    (lower : ∀ j : Fin 180,j.val<60→p.nodes j=p'.nodes j) : p=p' := by
  have rows:=canonical_rows_unique h sk p p' t t' x x' a b pos
  have nodes:=same_node p p' (fun l=>(rows l).2) lower
  have c0 : p.ht0=p'.ht0:=BitVec.eq_of_toNat_eq (rows 0).1
  have c1 : p.ht1=p'.ht1:=BitVec.eq_of_toNat_eq (rows 1).1
  have c2 : p.ht2=p'.ht2:=BitVec.eq_of_toNat_eq (rows 2).1
  have c3 : p.ht3=p'.ht3:=BitVec.eq_of_toNat_eq (rows 3).1
  cases p;cases p';simp_all

theorem submitted_wire_unique (h : Hash) (sk : SecretKey) (s s' : Wire.Signature) (p p' : Wire.Decoded)
    (decoded : Wire.decodeNodes s=some p) (decoded' : Wire.decodeNodes s'=some p') (t t' : SampleTape.Fields)
    (x x' : Node129) (a : CanonicalRows h sk p t x 4) (b : CanonicalRows h sk p' t' x' 4)
    (pos : t.1=t'.1) (nonce : p.nonce=p'.nonce) (retry : p.forest=p'.forest)
    (lower : ∀ j : Fin 180,j.val<60→p.nodes j=p'.nodes j) : s=s' := by
  have eq:=wire_unique h sk p p' t t' x x' a b pos nonce retry lower
  subst p'
  exact (Wire.encode_of_decode_nodes decoded).symm.trans (Wire.encode_of_decode_nodes decoded')

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.submitted_wire_unique
