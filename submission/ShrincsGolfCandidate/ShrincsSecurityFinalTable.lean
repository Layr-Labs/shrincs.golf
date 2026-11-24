import ShrincsGolfCandidate.ShrincsSecurityBlindExposure
import ShrincsGolfCandidate.ShrincsSecurityInstalledSignature
import ShrincsGolfCandidate.ShrincsSecurityRowCache
/-! The terminal verifier uses the installed SHA2 rows and the public digest entries programmed during the interaction. -/
namespace ShrincsGolfCandidate.ShrincsSecurityFinalTable
open ShrincsGolf OracleComp OracleSpec
open ShrincsSecurityBlindExposure (State)
open ShrincsSecurityCircuitLabels (Half)
open ShrincsSecurityHonestSplit (Answer merged top)
open ShrincsSecurityHonestLabels (Installed)
open ShrincsSecurityRowCache (CacheOK Tape)
open ShrincsSecuritySigningRows (Row)
open ShrincsSecurityShadowRead (watch)
open ShrincsSecurityDomainRates (tag)
open ShrincsSecurityDigestSignature (Node pk)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

def rows (s : State) : List Row := s.signed.map (fun e => ⟨e.1.2,e.2.1,e.2.2⟩)
def values (g : Half) (u : ShrincsSecurityHashSites.Source) : Node := ShrincsBytes.unpack (g u)
def root (g : Half) := values g (.inr top)
def signature (g : Half) := ShrincsSecurityLabelSign.labelSign (M:=Id) (values g)

def stamped (f : Answer) (s : State) : Answer := fun i => if watch i then (s.shadow.table i).getD (f i) else f i
noncomputable def oracle (f : Answer) (s : State) := merged (stamped f s)

theorem install {f : Answer} {g hi : Half} (installed : Installed f g hi) (s : State) : Installed (stamped f s) g hi := by
  constructor
  · exact installed.secret
  · intro v; simp only [stamped,ShrincsSecurityShadowRead.public_site, Bool.false_eq_true,if_false]; exact installed.at_site v

theorem public_key {f : Answer} {g hi : Half} (installed : Installed f g hi) (s : State) : pk (oracle f s) 0 = ShrincsBytes.pack (root g) := by
  exact (ShrincsSecurityHonestSplit.keygen (stamped f s)).symm.trans ((ShrincsSecurityHonestLabels.keygen (install installed s)).trans (@ShrincsBytes.pack_unpack 16 (g (.inr top))).symm)

theorem output {f : Answer} {g hi : Half} (installed : Installed f g hi) (s : State) (r d : BitVec 256) :
    ShrincsSecurityLabelSignature.honestWire (oracle f s) 0 r d = signature g r d := by
  exact (ShrincsSecurityLabelSignature.signature (oracle f s) 0 r d).symm.trans (congrArg (fun t => (ShrincsSecurityLabelSign.labelSign (M:=Id) t r d).run) (ShrincsSecurityInstalledSignature.read_eq (install installed s)))

theorem raw_value (f : Answer) (s : State) (q : Query) (hq : tag q ≠ 1) : oracle f s q = stamped f s (.inl q) := ShrincsSecurityHonestSplit.other _ _ hq

theorem recorded {f : Answer} {g hi : Half} (installed : Installed f g hi) {s : State} {tape : Tape}
    (ok : CacheOK (root g) tape s.shadow.table s.shadow.tape (rows s) s.freshDigests) (e : Row) (he : e ∈ rows s) :
    oracle f s (ShrincsSecuritySigningRows.request (oracle f s) 0 e) = e.digest := by
  have hq := (ok.signed e he).2
  have k := public_key installed s
  unfold ShrincsSecuritySigningRows.request; rw [k,ShrincsBytes.unpack_pack]
  rw [raw_value _ _ _ (by rw [ShrincsSecurityDomainRates.digest_tag]; decide),stamped,ShrincsSecurityShadowRead.digest,hq]; rfl

theorem same_when_saved (f : Answer) (s : State) (q : Query) (n : BitVec 256) (ht : tag q=3) (h : s.shadow.table (.inl q)=some n) : oracle f s q = n := by
  rw [raw_value _ _ _ (by omega),stamped]; simp [watch,ht,h]

theorem samples_covered {start : List ShrincsSecurityLifetimeTape.Row} {rs : List Row}
    (mem : ∀ e ∈ rs, (e.randomizer,e.digest) ∈ start) {d : BitVec 256}
    (cov : ShrincsSecurityDigestCoverage.covered (ShrincsSecuritySigningRows.history rs) (ShrincsSecurityDigestUniform.parse d)) :
    ShrincsSecurityDigestCoverage.covered (start.map (fun row => ShrincsSecurityDigestUniform.parse row.2)) (ShrincsSecurityDigestUniform.parse d) := by
  intro i; have h := cov i
  simp only [ShrincsSecurityDigestCoverage.revealed,ShrincsSecurityDigestCoverage.atPosition,List.mem_toFinset,List.mem_map,List.mem_filter,beq_iff_eq] at h ⊢
  obtain ⟨a,⟨ha,pos⟩,idx⟩ := h; obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
  exact ⟨_,⟨⟨(e.randomizer,e.digest),mem _ he,rfl⟩,pos⟩,idx⟩
end ShrincsGolfCandidate.ShrincsSecurityFinalTable
#print axioms ShrincsGolfCandidate.ShrincsSecurityFinalTable.recorded
#print axioms ShrincsGolfCandidate.ShrincsSecurityFinalTable.output
