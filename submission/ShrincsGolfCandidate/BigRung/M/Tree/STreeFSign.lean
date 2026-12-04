import ShrincsGolfCandidate.BigRung.M.Tree.STreeF
import ShrincsGolfCandidate.BigRung.M.Tree.Blocks.STREEF
import ShrincsGolfCandidate.BigRung.M.Main.SignForestReadback
import ShrincsGolfCandidate.BigRung.M.Main.Blocks.SignForestBlocks

namespace ShrincsGolfCandidate.BigRung.M.Tree.STREEF

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv (wordsToNat)
open ShrincsGolfCandidate.BigRung.Spec
open M.Main

private theorem keyWords (s : MachineState) (sk : SecretKey)
    (hw : ∀ j : Fin 4, s.getMem (word64 (32+8*j)) = sk.extractLsb' (64*j) 64) : skOf s = sk := by
  have w0 : s.getMem 32 = sk.extractLsb' 0 64 := hw 0
  have w1 : s.getMem 40 = sk.extractLsb' 64 64 := hw 1
  have w2 : s.getMem 48 = sk.extractLsb' 128 64 := hw 2
  have w3 : s.getMem 56 = sk.extractLsb' 192 64 := hw 3
  unfold skOf; rw [w0,w1,w2,w3]; apply BitVec.eq_of_toNat_eq
  simp only [wordsToNat,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat]
  have := sk.isLt; omega

theorem signSpec (H : Hash) (sk : SecretKey) : SignContracts.StreefSpec H M.Tree.Blocks.Sign.streeF.entry sk := by
  intro s tree idx sel rank pc ht reg _sp _loaded link idxMem hi selMem hs hr rev digits skMem _slots zero cb nb
  let p : Params := ⟨sk,idx,⟨tree,ht⟩,⟨sel,hs⟩,rank⟩
  have pre : Pre p s := ⟨reg,selMem,idxMem,hi,hr,keyWords s sk skMem,rev,digits,⟨cb 0 (by decide),cb 1 (by decide)⟩,nb,link⟩
  obtain ⟨u,run,ret,post⟩ := contract M.Tree.Blocks.Sign.streeF H p s pc pre
  have spec : p.prog = SignContracts.forestProg sk idx tree sel rank := rfl
  have vals : SignForestRecords.values H p = (eval H p.prog).2.1 := (congrArg (fun r => r.2.1) (prog_parts p H).2).symm
  have bitBase : p.bits = FOREST_EXTRA_BIT+CHILD_VALUES*tree := by rw [tail_bit_offsets.2.1,child_values_eq.1]; rfl
  have zeroBits (j : ℕ) (hj : j < 11) : Rv.tailBit s (p.bits+j) = false := by rw [bitBase]; exact zero j hj
  obtain ⟨records,tail,frame⟩ := SignForestRecords.readback H p s u (vals ▸ post.count) zeroBits (by
    intro a ns np; apply post.mem
    · change ¬ ((_ ∧ _) ∨ (_ ∧ _) ∨ (_ ∧ _) ∨ (_ ∧ _) ∨ (8192 ≤ a.toNat ∧ a.toNat < 24576)) at ns
      unfold Work Scratch Prefix; omega
    · change ¬ (p.slots+176 ≤ a.toNat ∧ a.toNat < p.slots+288) at np; unfold PathRange Params.path; omega)
  rw [vals,spec] at records
  refine ⟨u,steps,cycles,run,by decide,by decide,ret,post.root,?_,?_,?_,?_,post.regs .x2 (by decide),
    post.regs .x8 (by decide),post.regs .x9 (by decide)⟩
  · intro j hj; rw [← bitBase]; exact records j hj
  · intro e he
    have addr : 2048+16*(1+(CHILD_VALUES+FOREST_HEIGHT)*tree+CHILD_VALUES+e) = p.path+16*e := by
      change 2048+16*(1+18*tree+11+e) = (2064+288*tree+176)+16*e; omega
    unfold SignContracts.sigSlot; rw [addr]; exact post.path e he
  · rw [← bitBase]; exact tail
  · exact frame

theorem signEntry : M.Tree.Blocks.Sign.streeF.entry = M.Main.Blocks.Sign.forest.tree := rfl

theorem signCaller (H : Hash) (sk : SecretKey) : SignContracts.StreefSpec H M.Main.Blocks.Sign.forest.tree sk :=
  signSpec H sk

end ShrincsGolfCandidate.BigRung.M.Tree.STREEF

#print axioms ShrincsGolfCandidate.BigRung.M.Tree.STREEF.signSpec
#print axioms ShrincsGolfCandidate.BigRung.M.Tree.STREEF.signCaller
