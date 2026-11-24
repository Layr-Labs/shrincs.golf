import ShrincsGolfCandidate.ShrincsSecuritySigningRows
import ShrincsGolfCandidate.ShrincsSecurityReifiedTape
/-! A fresh digest is recorded at its first public read. A signed coordinate consumes one tape row on its first signing and keeps both values on repeated requests. -/
namespace ShrincsGolfCandidate.ShrincsSecurityRowCache
open ShrincsGolf OracleComp OracleSpec ShrincsPrivateCoupling ShrincsSecurityDigestPrior
open ShrincsSecurityDomainRates (tag)
open ShrincsSecurityLifetimeTape (install)
open ShrincsSecurityShadowRead (watch)
open ShrincsSecuritySigningRows (Row)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
abbrev Tape := List ShrincsSecurityLifetimeTape.Row
abbrev Fresh := List (Query × BitVec 256)

structure CacheOK (root : ShrincsSha2.Node) (start : Tape) (c : Cache) (tape : Tape) (rows : List Row) (fresh : Fresh) : Prop where
  signed : ∀ e ∈ rows, c (.inr (.inr e.message)) = some e.randomizer ∧ c (.inl (request root e.message e.randomizer)) = some e.digest
  assigned : ∀ m r, c (.inr (.inr m))=some r → ∃ e ∈ rows, e.message=m ∧ e.randomizer=r
  origin : ∀ q d, tag q=3 → c (.inl q)=some d → (q,d) ∈ fresh ∨ ∃ e ∈ rows, q=request root e.message e.randomizer ∧ d=e.digest
  remainder : ∀ x ∈ tape, x ∈ start
  samples : ∀ e ∈ rows, (e.randomizer,e.digest) ∈ start
  length : start.length ≤ tape.length+rows.length

theorem initial (root : ShrincsSha2.Node) (tape : Tape) : CacheOK root tape ∅ tape [] [] := by
  constructor <;> simp

theorem publicRead {root : ShrincsSha2.Node} {start tape : Tape} {c : Cache} {rows : List Row} {fresh : Fresh} (h : CacheOK root start c tape rows fresh)
    (q : Query) (d : BitVec 256) (empty : c (.inl q)=none) : CacheOK root start (c.cacheQuery (.inl q) d) tape rows ((q,d)::fresh) := by
  constructor
  · intro e he; obtain ⟨r,hd⟩ := h.signed e he; refine ⟨?_,?_⟩
    · rw [QueryCache.cacheQuery_of_ne]; exact r; simp
    · have ne : request root e.message e.randomizer ≠ q := by intro eq; rw [eq,empty] at hd; contradiction
      rw [QueryCache.cacheQuery_of_ne]; exact hd; simp [ne]
  · intro m r hr; apply h.assigned m r; rwa [QueryCache.cacheQuery_of_ne _ _ (by simp)] at hr
  · intro w y tagwy hy; by_cases e : w=q
    · subst w; rw [QueryCache.cacheQuery_self] at hy; exact Or.inl (Option.some.inj hy ▸ List.mem_cons_self)
    · rw [QueryCache.cacheQuery_of_ne _ _ (by simp [e])] at hy; rcases h.origin w y tagwy hy with old | sign; exact Or.inl (List.mem_cons_of_mem _ old); exact Or.inr sign
  · exact h.remainder
  · exact h.samples
  · exact h.length

theorem repeated {root : ShrincsSha2.Node} {start tape : Tape} {c : Cache} {rows : List Row} {fresh : Fresh} (h : CacheOK root start c tape rows fresh)
    (m : Message) (r d : BitVec 256) (hr : c (.inr (.inr m))=some r) (hd : c (.inl (request root m r))=some d) :
    CacheOK root start c tape (⟨m,r,d⟩::rows) fresh := by
  obtain ⟨e,he,hm,hv⟩ := h.assigned m r hr
  have eq : e.digest=d := by have ec := (h.signed e he).2; rw [hm,hv,hd] at ec; exact (Option.some.inj ec).symm
  constructor
  · intro a ha; rcases List.mem_cons.mp ha with rfl | old; exact ⟨hr,hd⟩; exact h.signed a old
  · intro m' r' z; obtain ⟨u,hu,hh⟩ := h.assigned m' r' z; exact ⟨u,List.mem_cons_of_mem _ hu,hh⟩
  · intro q y w z; rcases h.origin q y w z with fresh | ⟨u,hu,hh⟩; exact Or.inl fresh; exact Or.inr ⟨u,List.mem_cons_of_mem _ hu,hh⟩
  · exact h.remainder
  · intro a ha; rcases List.mem_cons.mp ha with rfl | old; exact hv ▸ eq ▸ h.samples e he; exact h.samples a old
  · have hh:=h.length; simp only [List.length_cons]; omega

theorem newRow {root : ShrincsSha2.Node} {start tape : Tape} {c : Cache} {rows : List Row} {fresh : Fresh} (m : Message) (r d : BitVec 256)
    (h : CacheOK root start c ((r,d)::tape) rows fresh) (hr : c (.inr (.inr m))=none) (hq : c (.inl (request root m r))=none) :
    CacheOK root start (install c (root,m) (r,d)) tape (⟨m,r,d⟩::rows) fresh := by
  let q := request root m r
  have oldm (e : Row) (he : e ∈ rows) : e.message≠m := by intro eq; have e1 := (h.signed e he).1; rw [eq,hr] at e1; contradiction
  have oldq (e : Row) (he : e ∈ rows) : request root e.message e.randomizer ≠ q := fun eq => oldm e he (same_message eq)
  constructor
  · intro e he; rcases List.mem_cons.mp he with rfl | he
    · simp [install]
    · obtain ⟨a,b⟩ := h.signed e he; simpa [install,QueryCache.cacheQuery_of_ne,oldm e he,oldq e he,q] using And.intro a b
  · intro x y he; by_cases eq : x=m
    · subst x; simp [install] at he; exact ⟨⟨m,r,d⟩,List.mem_cons_self,rfl,he⟩
    · simp [install,QueryCache.cacheQuery_of_ne,eq] at he; obtain ⟨e,hm,hh⟩ := h.assigned _ _ he; exact ⟨e,List.mem_cons_of_mem _ hm,hh⟩
  · intro x y ht he; by_cases eq : x=q
    · subst x; simp [install,q] at he; exact Or.inr ⟨⟨m,r,d⟩,List.mem_cons_self,rfl,he.symm⟩
    · simp [install,QueryCache.cacheQuery_of_ne,q] at he; rw [QueryCache.cacheQuery_of_ne _ _ (by simpa [q] using eq)] at he
      rcases h.origin x y ht he with hh | ⟨e,he,hh⟩; exact Or.inl hh; exact Or.inr ⟨e,List.mem_cons_of_mem _ he,hh⟩
  · exact fun x hx => h.remainder x (List.mem_cons_of_mem _ hx)
  · intro e he; rcases List.mem_cons.mp he with rfl | he; exact h.remainder _ List.mem_cons_self; exact h.samples e he
  · have hn:=h.length; simp only [List.length_cons] at hn ⊢; omega
end ShrincsGolfCandidate.ShrincsSecurityRowCache
#print axioms ShrincsGolfCandidate.ShrincsSecurityRowCache.publicRead
#print axioms ShrincsGolfCandidate.ShrincsSecurityRowCache.newRow
