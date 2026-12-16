-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Family10
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace Pair54.Local11
open Row Row.CDF P512G Finset
open ShrincsGolfCandidate.CodeW (Pth roundL agr)
abbrev Rank := Fin 512
def digits (ws : Words) (v : Rank) (k : ℕ) := (ws.getD v.val []).getD k 0
def capped (ws : Words) (cp : List ℕ) :=
  ws.all fun w => (List.range 4).all fun k => decide (w.getD k 0 ≤ cp.getD k 0)

theorem code {ws : Words} {cp : List ℕ} {T : T4} (len : ws.length = 512)
    (bound : capped ws cp = true)
    (g : Grid ws T (cp.getD 0 0 + 2) (cp.getD 1 0 + 2)
      (cp.getD 2 0 + 2) (cp.getD 3 0 + 2)) : CdOk (digits ws) cp T where
  le v k hk := by
    have hv : v.val < ws.length := len.symm ▸ v.isLt
    simp only [capped, List.all_eq_true, List.mem_range, decide_eq_true_eq] at bound
    simpa [digits,List.getD_eq_getElem?_getD,hv,get_eq] using bound ws[v.val] (List.getElem_mem hv) k hk
  N t ht := by
    simp only [g4,get_eq]
    change (↑(read T (t 0) (t 1) (t 2) (t 3)) : ℤ) = _
    simp only [get_eq] at ht
    rw [lookup g (Nat.lt_succ_of_le (ht 0 (by decide))) (Nat.lt_succ_of_le (ht 1 (by decide)))
      (Nat.lt_succ_of_le (ht 2 (by decide))) (Nat.lt_succ_of_le (ht 3 (by decide))),
      ← sum_tally len, Nat.cast_sum]
    apply sum_congr rfl
    intro v _
    have e : (∀ k < 4, digits ws v k < t k) ↔
        (digits ws v 0 < t 0 ∧ digits ws v 1 < t 1 ∧ digits ws v 2 < t 2 ∧ digits ws v 3 < t 3) := by
      constructor
      · exact fun h => ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide)⟩
      · rintro ⟨h0,h1,h2,h3⟩ k hk
        interval_cases k <;> assumption
    rw [ind_iff e]
    unfold digits box ind
    split_ifs <;> simp_all only [Nat.cast_zero,Nat.cast_one]

theorem cd0 : CdOk (digits first) [4,6,8,8] Head0.ranks :=
  code first_size (by decide +kernel) initial
theorem cd1 : CdOk (digits Row.wide) [7,7,6,3] Head1.ranks :=
  code wide_size (by decide +kernel) broad
theorem cdRaw : CdOk (digits raw) [6,6,7,5] Split.ranks0 :=
  code raw_size (by decide +kernel) narrowRaw
theorem cdSynth : CdOk (digits synth) [5,6,7,5] Split.ranks1 :=
  code synth_size (by decide +kernel) narrowSynth

-- A head depth is exactly the first point of disagreement.
theorem depth (l x : Lf) (k : ℕ) (hk : k < 4) :
    (agr 4 k l.val x.val ↔ k ≤ lv l x) ∧
    (agr 4 k l.val x.val ∧ ¬agr 4 (k+1) l.val x.val ↔ lv l x = k) := by
  interval_cases k <;> unfold agr lv <;> split_ifs <;> norm_num <;> omega

variable {U q : ℕ} {r : Fin 15}
def tip (hr : r.val < 2) (p : Pth U) : Lf :=
  ⟨lf p r.val, by simpa [roundL,hr] using lf_bound p r.val (by omega)⟩
def mine (v : Visitors U q) (p : Pth U) (r : Fin 15) :=
  univ.filter fun i => own (v i) r.val = own p r.val
def rank (hr : r.val < 2) (a : Slot r) : Rank := ⟨a.2.val, by simpa [hr] using a.2.isLt⟩

-- A foreign visitor can open a child. It never supplies a word for an target owner.
theorem occupy (hr : r.val < 2) {s : Bool} {v : Visitors U q} {p : Pth U}
    {b : Fin q → Slot r} {a : Slot r} (h : direct s v p r b a) :
    P512G.cov (digits (book U s r.val)) (mine v p r) (digits (book U s r.val) (rank hr a))
      (tip hr p) (fun i => tip hr (v i)) (fun i => rank hr (b i)) := by
  intro k hk
  have hk := mem_range.mp hk
  have hl : roundL r.val = 4 := if_pos hr
  have h14 : r.val < 14 := by omega
  rcases h.2 k (by simpa only [if_pos h14,hl] using hk) with ⟨i,hi,hh⟩ | ⟨_,ho⟩
  · left
    refine ⟨⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩,?_⟩
    have d := depth (tip hr p) (tip hr (v i)) k hk
    simp only [help,leaf,hl,if_pos h14] at hh
    rcases hh with ⟨ha,hb⟩ | ⟨e,_⟩
    · exact ⟨d.1.mp ha,hb.imp (fun hn => d.2.mp ⟨ha,hn⟩) id⟩
    · omega
  · right
    intro x hx
    have d := (depth (tip hr p) x k hk).2.mpr (mem_Dk.mp hx)
    rw [hl] at ho
    obtain ⟨i,hi⟩ := ho x.val x.isLt d.1 d.2
    refine ⟨i, Fin.ext ?_⟩
    change lf (v i) r.val = x.val
    rw [own] at hi
    unfold ShrincsGolfCandidate.CodeW.child at hi
    rw [hl] at hi
    have hu := (tip hr (v i)).isLt
    change lf (v i) r.val < 16 at hu
    norm_num at hi
    omega
end Pair54.Local11
