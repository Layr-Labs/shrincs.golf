-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Security.StoppedPrefix
import ShrincsGolfCandidate.CamusA156.Scheme.Security.HardPath
import ShrincsGolfCandidate.CamusA156.Scheme.Security.FrozenTrust
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 22000
set_option maxHeartbeats 300000
set_option maxRecDepth 1600
section
noncomputable section
namespace A156.TopSep
open A156.Flow A156.Window A156.Trace A156.Frequency A156.Sampling
open A156.Support A156.Supply A156.Frozen A156.Detach A156.Paid A156.Leaves
open A156.P2 A156.P2.Wire A156.P2.Hard
open scoped Classical
attribute [local irreducible] Frozen.choose topMatch
theorem batchM_blocks_le_hardAt (h : World) (c : Ctx)
   (hask : ∀ k i n x y,blocks (play h (c.ask k i n x y).run).1 ≤ 1) :
   ∀ (t : Tr) (k i : Nat) (s : St),
     blocks (play h (batchM c t k i s).run).1 ≤ t.hardAt:=by
 intro t
 induction t with
 | tip r =>
   intro k i s
   cases s with
   | join =>
     change blocks (play h (pure ([],[]) : CoreJob (List Node × List VT)).run).1 ≤ _
     rw [coreJob_pure_blocks]
     exact Nat.zero_le _
   | tip seen =>
     rw [batchM,coreJob_bind_blocks,coreJob_pure_blocks,Nat.add_zero]
     have hfor:=forL_blocks_le (fun n=>c.ask k i n (c.lv k i).1 (c.lv k i).2)
       ((List.range r).drop seen.length) h (fun n=>hask k i n _ _)
     have hlen : ((List.range r).drop seen.length).length ≤ r:=by
       simp [List.length_drop,List.length_range]
     simp only [Tr.hardAt]
     omega
 | join b n tl tr ihl ihr =>
   intro k i s
   cases s with
   | tip =>
     change blocks (play h (pure ([],[]) : CoreJob (List Node × List VT)).run).1 ≤ _
     rw [coreJob_pure_blocks]
     exact Nat.zero_le _
   | join seen l r _ _ _ =>
     rw [batchM,coreJob_bind_blocks,coreJob_bind_blocks,coreJob_bind_blocks,
       coreJob_pure_blocks,Nat.add_zero]
     let L:=eval h (batchM c tl (k - 1) (2 * i) l)
     let R:=eval h (batchM c tr (k - 1) (2 * i + 1) r)
     have hL:=ihl (k - 1) (2 * i) l
     have hR:=ihr (k - 1) (2 * i + 1) r
     have hadd:=addM_blocks_le h c hask k i
       (dl b n L.1 R.1 ++ ((pairs b L.2 R.2).take n).map fun p=>(p.1.val,p.2.val)) seen
     have hF : (dl b n L.1 R.1).length ≤ n:=by
       unfold dl
       exact List.length_take_le n _
     have hC : ((pairs b L.2 R.2).take n).length ≤ n :=
       List.length_take_le n _
     simp only [List.length_append,List.length_map,Tr.hardAt] at hadd ⊢
     change blocks (play h (batchM c tl (k - 1) (2 * i) l).run).1 +
         (blocks (play h (batchM c tr (k - 1) (2 * i + 1) r).run).1 +
          blocks (play h (addM c k i
            (dl b n L.1 R.1 ++ ((pairs b L.2 R.2).take n).map fun p=>(p.1.val,p.2.val))
            seen).run).1) ≤ _
     omega
theorem searchM_blocks_le_two_hard (h : World) (c : Ctx)
  (hask : ∀ k i n x y,blocks (play h (c.ask k i n x y).run).1 ≤ 1)
  (t : Tr) (k : Nat) :
  blocks (play h (searchM c t k).run).1 ≤ 2 * t.hard:=by
 cases t with
 | tip r =>
  rw [searchM,coreJob_pure_blocks]
  exact Nat.zero_le _
 | join b n tl tr =>
  obtain ⟨_,_,hpot,_⟩:=fillM_inv_pot h b
   (nextM c tl (k - 1) 0) (nextM c tr (k - 1) 1)
   (StInv h c tl (k - 1) 0) (StInv h c tr (k - 1) 1)
   (stPot tl) (stPot tr)
   (nextM_clean_step h c tl (k - 1) 0)
   (nextM_clean_step h c tr (k - 1) 1)
   (nextM_inv_pot h c hask tl (k - 1) 0)
   (nextM_inv_pot h c hask tr (k - 1) 1)
   (tl.cap + tr.cap) ⟨St.init tl,St.init tr,[],[],[]⟩
   (stInv_init h c tl (k - 1) 0) (stInv_init h c tr (k - 1) 1)
  rw [stPot_init,stPot_init] at hpot
  rw [searchM,coreJob_bind_blocks]
  cases hres : eval h (fillM b (nextM c tl (k - 1) 0) (nextM c tr (k - 1) 1)
    (tl.cap + tr.cap) ⟨St.init tl,St.init tr,[],[],[]⟩) with
  | mk _ a =>
   rw [hres] at hpot
   dsimp only at hpot ⊢
   cases a.q with
   | cons p ps =>
    rw [coreJob_pure_blocks,Nat.add_zero]
    simp only [Tr.hard]
    omega
   | nil =>
    rw [coreJob_bind_blocks,coreJob_bind_blocks,coreJob_pure_blocks,Nat.add_zero]
    have hL:=batchM_blocks_le_hardAt h c hask tl (k - 1) 0 a.l
    have hR:=batchM_blocks_le_hardAt h c hask tr (k - 1) 1 a.r
    simp only [Tr.hard]
    omega
theorem topMatch_blocks_le_hard (rows : List Node) (g : World) :
  blocks (play g (topMatch rows).run).1 ≤ 265300:=by
 have h1:=searchM_blocks_le_two_hard g (treeCtx 3 0 rows)
  (treeCtx_ask_blocks 3 0 rows g) (htShape 3) (ht 3)
 have h2:=frozen_hard_shapes.2.2.2.1
 unfold topMatch
 omega
def TopMgfSignCanonical (z₀ : World) : Prop :=
 mgfLe zSignHi (topMatch []).run (allTables z₀ privTop)
  (zSignHi ^ (a156RowBlocks 0 - 381615))
def TopMgfKeyCanonical (z₀ : World) : Prop :=
 mgfLe zKeyHi (topMatch []).run (allTables z₀ privTop)
  (zKeyHi ^ (KEYGEN_TOP_BLOCKS - 381615))
theorem topMatch_mgf_of_canonical (sk : Secret) (msg : Message) {z₀ : World}
    (hcanon : TopMgfSignCanonical z₀) :
    ∀ rows xs,(∀ q,(flowQueryLayout1 sk msg).isTopQ q→ Balanced xs q)→
      mgfLe zSignHi (topMatch rows).run xs (zSignHi ^ (a156RowBlocks 0 - 381615)):=by
  intro rows xs hbal
  apply mgfLe_of_balanced (privTop_balanced_of_isTopQ1 hbal)
  intro g₀ _
  unfold mgfLe mgfSum
  rw [ratSum_rebind_eq (w:=fun g=>zSignHi ^ blocks (play g (topMatch rows).run).1)
        (fun g h eq=>by
          dsimp only
          have hb : blocks (play h (topMatch rows).run).1=blocks (play g (topMatch rows).run).1 :=
            topMatch_blocks_depends_only_on_privTop rows g h eq
          rw [hb]) g₀ z₀,
      allTables_length_eq privTop g₀ z₀]
  change mgfSum zSignHi (topMatch rows).run (allTables z₀ privTop) ≤ _
  rw [topMatch_mgfSum_eq_nil zSignHi z₀ rows]
  exact hcanon
theorem topMatch_mgf_key_of_canonical (sk : Secret) {z₀ : World}
    (hcanon : TopMgfKeyCanonical z₀) :
    ∀ rows xs,(∀ q,(flowQueryLayout1 sk 0).isTopQ q→ Balanced xs q)→
      mgfLe zKeyHi (topMatch rows).run xs (zKeyHi ^ (KEYGEN_TOP_BLOCKS - 381615)):=by
  intro rows xs hbal
  apply mgfLe_of_balanced (privTop_balanced_of_isTopQ1 hbal)
  intro g₀ _
  unfold mgfLe mgfSum
  rw [ratSum_rebind_eq (w:=fun g=>zKeyHi ^ blocks (play g (topMatch rows).run).1)
        (fun g h eq=>by
          dsimp only
          have hb : blocks (play h (topMatch rows).run).1=blocks (play g (topMatch rows).run).1 :=
            topMatch_blocks_depends_only_on_privTop rows g h eq
          rw [hb]) g₀ z₀,
      allTables_length_eq privTop g₀ z₀]
  change mgfSum zKeyHi (topMatch rows).run (allTables z₀ privTop) ≤ _
  rw [topMatch_mgfSum_eq_nil zKeyHi z₀ rows]
  exact hcanon
theorem frozenKeygenPremises1_of_canonical (sk : Secret) {z₀ : World}
    (hcanon : TopMgfKeyCanonical z₀) : FrozenKeygenPremises1 sk :=
  ⟨topMatch_mgf_key_of_canonical sk hcanon⟩
end A156.TopSep
end
end
section
namespace A156.V1
open A156.Flow A156.Frozen A156.Paid A156.Trace A156.Window
attribute [local irreducible] topRows topMatch retained
theorem free_result {α : Type} (y : α) (g : World) :
    blocks (play g (Plan.done y)).1=0:=rfl
theorem root_cost (h : World) (v : Matched) :
  blocks (play h (.ask (rootKey (root (forget v))) fun z => .done (pkOf z))).1 ≤ 1 :=
 Nat.le_refl 1
theorem afterRows (p : Job (List Node)) (g : World)
  (f : List Node→ Job (Option Pick))
  (hc : ∀ rs,blocks (play g (f rs)).1 ≤ 265300)
  (first : blocks (play g p).1=381615) :
  blocks (play g (witnessRows p f)).1 ≤ 647327:=by
 simp only [witnessRows,link_blocks,free_result,Nat.add_zero,first]
 exact Nat.le_trans (Nat.add_le_add_left (hc _) 381615) (by decide)
theorem retained_cost (k : Key) (h : World) : blocks (play h (retained k)).1 ≤ 647327:=by
 unfold retained
 exact afterRows (topRows k) h (fun rs=>(topMatch rs).run)
  (fun rs=>TopSep.topMatch_blocks_le_hard rs h) (table_size k h).2
theorem gen_price (p : Job Matched) (h : World) (b : blocks (play h p).1 ≤ 647327) :
  blocks (play h (link p fun v => .ask (rootKey (root (forget v)))
   fun z => .done (pkOf z))).1 ≤ 647328:=by
 simp only [link_blocks]
 exact Nat.add_le_add b (root_cost h _)
theorem keygen_cost (sk : Secret) (h : World) :
  blocks (play h (generate sk)).1 ≤ 647328 :=
 gen_price (retained (seedOf sk)) h (retained_cost (seedOf sk) h)
end A156.V1
end

