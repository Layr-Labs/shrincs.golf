-- 2026-12-18, Kasimir. Paired rank dispatch and memory frames adapted from PR 1008, 95b69c39d6fd.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.Machine.FtsSignBase
set_option debug.skipKernelTC true

/-! # `bgs_sign`: the loop over the owners of a round -/

namespace ShrincsGolfCandidate.S2769.Machine.Mid.Sign

open PairedVerify (Item signRounds)
open FtsSignP (getMem_frame node_frame frame_of_eq frame_sub cost_add cost_steps cost_mono
    gSlot eEnd eEnd_eq eEnd_le eEnd_succ uLog_mem nCap nOwners_cap)
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

/-! ### The edge list of an owner has one entry per level -/

def normL (n : Nat) (l : List Node) : List Node := (List.range n).map fun i => l.getD i 0
theorem normL_length (n : Nat) (l : List Node) : (normL n l).length = n := by simp [normL]
theorem normL_self {n : Nat} {l : List Node} (h : l.length = n) : normL n l = l := by
  apply List.ext_getElem (by rw [normL_length, h])
  intro i h1 h2
  simp [normL, h2]
theorem normL_getD {n i : Nat} (l : List Node) (h : i < n) : (normL n l).getD i 0 = l.getD i 0 := by
  simp [normL, List.getD_eq_getElem?_getD, h]

/-- The first three round-zero edges come from the winning search. -/
def edgeCount (r d : Nat) := d - if r = 0 then 3 else 0

theorem edgeCount_eq (r : Nat) :
    edgeStart r + edgeCount r (roundL r) = ftsEdgeOff r + roundL r := by
  by_cases h : r = 0
  · subst r; rfl
  · simp [edgeCount,edgeStart,h]

theorem climb_norm (U pos r ow lf : Nat) (ds : List Nat) : ∀ d cur, (if r = 0 then 3 else 0) < d →
    (fun x => (x.1, normL (edgeCount r d) x.2)) <$> ftsClimbM U pos r ow lf ds d cur = ftsClimbM U pos r ow lf ds d cur
  | 0, _, h => by omega
  | d + 1, cur, h => by
    rw [ftsClimbM, map_bind]
    refine bind_congr fun ch => ?_
    dsimp only
    split_ifs with hs
    · have he : edgeCount r (d+1) = 1 := by unfold edgeCount; split_ifs at * <;> omega
      rw [map_pure,he]; rfl
    · have h' : (if r = 0 then 3 else 0) < d := by split_ifs at * <;> omega
      rw [map_bind]
      refine bind_congr fun nxt => ?_
      rw [← climb_norm U pos r ow lf ds d nxt h', bind_map_left, map_bind]
      refine bind_congr fun x => ?_
      rw [map_pure]
      exact congrArg pure (Prod.ext rfl (normL_self (by
        rw [List.length_append, normL_length, List.length_singleton]
        unfold edgeCount; omega)))

def normO (r : Nat) (o : List (Node × Node) × Node × List Node) : List (Node × Node) × Node × List Node :=
  (o.1, o.2.1, normL (edgeCount r (roundL r)) o.2.2)

theorem owner_norm (U : Nat) (seed : List Node) (pos r : Nat) (tops : List (Node × Node)) (mg : List (List Node)) (lf : Nat) (ds : List Nat) (ow : Nat) :
    normO r <$> ftsOwnerM U seed pos r tops mg lf ds ow = ftsOwnerM U seed pos r tops mg lf ds ow := by
  rw [ftsOwnerM, map_bind]
  refine bind_congr fun lv => ?_
  rw [← climb_norm U pos r ow lf ds (roundL r) _ (by unfold roundL; split_ifs <;> omega)]
  rw [bind_map_left, map_bind]
  refine bind_congr fun x => ?_
  rw [map_pure, normO, normL_self (normL_length _ _)]

/-- Edge slots and guard slots written, if the opened owner is among the owners (`a`). -/
def wL (a : Bool) (r : Nat) : Nat := if a then edgeCount r (roundL r) else 0
def wG (a : Bool) (r : Nat) : Nat := if a then gSlot r else 0

/-- Words that some owners of round `r` change, when their tops go to `[lo, hi)`; `a` says whether the opened owner is one of them. -/
def owR (a : Bool) (r lo hi sp : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1240, 0x1260), (0x4500, 0x4540), (0x5c200, 0x5c600), (lo, hi), (sp - 144, sp),
    (slotA (1 + edgeStart r), slotA (1 + edgeStart r + wL a r)), (slotA 0, slotA (wG a r))]

/-- `n` is outside the words of `owR`. -/
theorem owR_out {a : Bool} {r lo hi sp n w : Nat} (h1 : n + w < 0x1000 ∨ 0x1060 ≤ n) (hd : n + w < 0x1240 ∨ 0x1260 ≤ n) (h2 : n + w < 0x4500 ∨ 0x4540 ≤ n)
    (h3 : n + w < 0x5c200 ∨ 0x5c600 ≤ n) (h4 : n + w < lo ∨ hi ≤ n) (h5 : n + w < sp - 144 ∨ sp ≤ n)
    (h6 : n + w < slotA (1 + edgeStart r) ∨ slotA (1 + edgeStart r + wL a r) ≤ n)
    (h7 : n + w < slotA 0 ∨ slotA (wG a r) ≤ n) : ∀ x ∈ owR a r lo hi sp, n + w < x.1 ∨ x.2 ≤ n := by
  simp only [owR, List.forall_mem_cons]
  exact ⟨h1, hd, h2, h3, h4, h5, h6, h7, fun _ h => absurd h List.not_mem_nil⟩

theorem off_le : ∀ r < 15, ftsEdgeOff r + roundL r ≤ 46 := by decide
theorem gSlot_le (r : Nat) : gSlot r ≤ 1 := by unfold gSlot; split_ifs <;> decide
theorem wL_le (a : Bool) (r : Nat) : wL a r ≤ roundL r := by unfold wL edgeCount; split_ifs <;> omega
theorem wG_le (a : Bool) (r : Nat) : wG a r ≤ gSlot r := by unfold wG; split_ifs <;> omega

/-- The easy case: far from slots, buffers and hash words. -/
theorem owR_far {a : Bool} {r lo hi sp n w : Nat} (hr : r < 15) (h1 : n + w < 0x1000 ∨ 0x1060 ≤ n) (hd : n + w < 0x1240 ∨ 0x1260 ≤ n) (h2 : n + w < 0x2000 ∨ 0x5c600 ≤ n)
    (h4 : n + w < lo ∨ hi ≤ n) (h5 : n + w < sp - 144 ∨ sp ≤ n) : ∀ x ∈ owR a r lo hi sp, n + w < x.1 ∨ x.2 ≤ n := by
  have := off_le r hr; have := gSlot_le r; have := wL_le a r; have := wG_le a r
  have := edgeCount_eq r
  have : wL a r ≤ edgeCount r (roundL r) := by unfold wL; split <;> omega
  refine owR_out h1 hd ?_ ?_ h4 h5 ?_ ?_ <;> (try unfold slotA) <;> omega

/-- Everything the owners of round `r` read; it survives an owner. -/
def buffers (r src dst : Nat) : Prop :=
  (src = 0xa0000 ∨ src = 0xa8000) ∧
  (if r = 0 then dst = 0xc0000 else src = 0xa0000 ∧ dst = 0xa8000 ∨ src = 0xa8000 ∧ dst = 0xa0000)




theorem owner_lt (gd : Item) {r : Nat} (hr : r < 15) : gd.owner r < nOwners gd.pos.U r :=
  FtsSignP.owner_lt (PairedVerify.old gd) hr

structure OwEnv (s : MachineState) (seed : List Node) (gd : Item) (r src dst : Nat) (tops : List (Node × Node)) (mg : List (List Node)) : Prop where
  len : mg.length = smGroups gd.pos.U r
  row : RowAt s r mg
  ro : BookMem s
  dig : DigMem s gd
  sd : r = 14 → SeedsAt s seed
  args : Args s gd r src dst
  tp : r = 14 ∨ tops.length = nOwners gd.pos.U (r + 1) ∧ TopsAt s src tops
/-- A digest survives any change outside its words. -/
theorem dig_frame {rs : List (Nat × Nat)} {s t : MachineState} {gd : Item} (h : MemEqOutside rs s t)
    (hd : ∀ n, 0x10e0 ≤ n → n < 0x1120 ∨ 0x1400 ≤ n → n < 0x1578 → ∀ r ∈ rs, n < r.1 ∨ r.2 ≤ n) (g : DigMem s gd) : DigMem t gd := by
  have q : ∀ n, 0x10e0 ≤ n → n < 0x1120 ∨ 0x1400 ≤ n → n < 0x1578 → t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) :=
    fun n h1 h2 h3 => getMem_frame h (by omega) (hd n h1 h2 h3)
  refine ⟨(q 0x10e0 (by decide) (by decide) (by decide)).trans g.pos, fun l hl => ?_, (q 0x1110 (by decide) (by decide) (by decide)).trans g.own0,
    (q 0x1118 (by decide) (by decide) (by decide)).trans g.uLog, fun r hr => ?_, fun r hr => ?_, fun r => ?_⟩
  · rw [← g.leaf l hl, bv_ofNat_add 0x10e0]; exact q _ (by omega) (by omega) (by omega)
  · rw [← g.leaves r hr, bv_ofNat_add 0x1400]; exact q _ (by omega) (by omega) (by omega)
  · rw [← g.owners r hr, bv_ofNat_add 0x1480]; exact q _ (by omega) (by omega) (by omega)
  · have := r.isLt; rw [← g.words r, bv_ofNat_add 0x1500]; exact q _ (by omega) (by omega) (by omega)

theorem ro_frame {rs : List (Nat × Nat)} {s t : MachineState} (h : MemEqOutside rs s t)
    (hd : ∀ n, bookBase ≤ n → ∀ r ∈ rs, n < r.1 ∨ r.2 ≤ n)
    (g : BookMem s) : BookMem t := by
  refine ⟨?_, ?_⟩
  · intro i hi
    rw [← g.edge i hi]
    rw [Survive.verifyData_length] at hi
    exact getMem_frame h (by unfold Survive.RO_FOLD_ODD; omega)
      (hd _ (by unfold Survive.RO_FOLD_ODD bookBase; omega))
  · intro i hi
    rw [← g.mid i hi]
    rw [bytes_len] at hi
    exact getMem_frame h (by unfold bookBase; omega) (hd _ (by omega))

theorem seed_frame {rs : List (Nat × Nat)} {s t : MachineState} {seed : BitVec 128} (h : MemEqOutside rs s t)
    (hd : ∀ r ∈ rs, 0x18 < r.1 ∨ r.2 ≤ 0x10) (g : SkSeedInMem s seed) : SkSeedInMem t seed :=
  ⟨(getMem_frame h (n := 0x10) (by decide) fun r hr => by have := hd r hr; omega).trans g.1,
    (getMem_frame h (n := 0x18) (by decide) fun r hr => by have := hd r hr; omega).trans g.2⟩

theorem tops_frame {rs : List (Nat × Nat)} {s t : MachineState} {a : Nat} {tops : List (Node × Node)} (h : MemEqOutside rs s t)
    (ha : a < 2 ^ 32) (hl : tops.length ≤ 512) (hd : ∀ n, a ≤ n → n + 16 < a + 0x8000 → ∀ r ∈ rs, n + 16 < r.1 ∨ r.2 ≤ n)
    (g : TopsAt s a tops) : TopsAt t a tops := fun i hi =>
  ⟨node_frame h (by omega) (hd _ (by omega) (by omega)) (g i hi).1, node_frame h (by omega) (hd _ (by omega) (by omega)) (g i hi).2⟩

theorem OwEnv.next {s t : MachineState} {seed : List Node} {gd : Item} {r src dst lo hi : Nat} {tops : List (Node × Node)} {mg : List (List Node)} {a : Bool}
    (h : OwEnv s seed gd r src dst tops mg) (hr : r < 15) (hbuf : buffers r src dst)
    (hlo : dst ≤ lo) (hhi : hi ≤ dst + 0x8000)
    (hg : RegsPreserved (.x20 :: callerClob) s t) (hm : MemEqOutside (owR a r lo hi (s.getReg .x2).toNat) s t) : OwEnv t seed gd r src dst tops mg := by
  rw [h.args.sp] at hm
  change MemEqOutside (owR a r lo hi 0xfa0000) s t at hm
  unfold buffers at hbuf
  have hd : dst = 0xa0000 ∨ dst = 0xa8000 ∨ dst = 0xc0000 := by split_ifs at hbuf <;> omega
  have hlen : mg.length ≤ 1024 := by rw [h.len]; unfold smGroups nOwners; split_ifs <;> omega
  have far : ∀ n w, n + w < 0x1000 ∨ 0x1060 ≤ n → n + w < 0x1240 ∨ 0x1260 ≤ n →
      n + w < 0x2000 ∨ 0x5c600 ≤ n → n + w < lo ∨ hi ≤ n →
      n + w < 0xf9ff70 ∨ 0xfa0000 ≤ n →
      ∀ x ∈ owR a r lo hi 0xfa0000, n + w < x.1 ∨ x.2 ≤ n :=
    fun n w a b c d e => owR_far hr a b c d e
  refine ⟨h.len, ?_, ?_, ?_, ?_, h.args.keep hg, ?_⟩
  · intro l u i hi j hj
    have : dst ≤ 0xa8000 := by split_ifs at hbuf <;> omega
    exact node_frame hm (by omega) (far _ 16 (by omega) (by omega) (by omega) (by omega) (by omega))
      (h.row l u i hi j hj)
  · refine ro_frame hm (fun n hn => ?_) h.ro
    unfold bookBase at hn
    exact far n 0 (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact dig_frame hm (fun n a b c => far n 0 (by omega) (by omega) (by omega) (by omega) (by omega)) h.dig
  · intro he i hi
    obtain ⟨⟨a,b⟩,hb⟩ := h.sd he i hi
    rw [bv_ofNat_add] at b
    refine ⟨⟨(getMem_frame hm (n := 0x50000 + 16*i) (by omega) ?_).trans a,?_⟩,hb⟩
    · subst r
      simp [owR,slotA,wL,wG,gSlot,edgeCount,edgeStart,ftsEdgeOff,roundL]
      split_ifs <;> omega
    · rw [bv_ofNat_add]
      refine (getMem_frame hm (n := 0x50000 + 16*i+8) (by omega) ?_).trans b
      subst r
      simp [owR,slotA,wL,wG,gSlot,edgeCount,edgeStart,ftsEdgeOff,roundL]
      split_ifs <;> omega
  · refine h.tp.imp id fun ⟨a,b⟩ => ⟨a, tops_frame hm (by omega) ?_ ?_ b⟩
    · rw [a]; exact (nOwners_cap gd.pos (r+1)).1
    · intro n hn hn'
      exact far _ 16 (by omega) (by omega) (by omega) (by split_ifs at hbuf <;> omega) (by omega)

end ShrincsGolfCandidate.S2769.Machine.Mid.Sign
