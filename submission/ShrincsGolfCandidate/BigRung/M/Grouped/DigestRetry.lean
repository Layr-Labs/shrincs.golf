import ShrincsGolfCandidate.BigRung.M.Grouped.DigestOnce

namespace ShrincsGolfCandidate.BigRung.M.Grouped.DigestRun
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open Ver.Start (Inputs Keep Run Parsed Blocks)
open Spec (SigFlat randomizer digestInput Admissible)
open Image (verifyImage)

def groupSearch (v : Inputs) (r : BitVec 128) (n fuel : Nat) :=
  Spec.search (digestInput r v.msg) Spec.frozen.parseDigest n fuel

def SearchEnd (B : Blocks verifyImage) (v : Inputs) (H : Hash) (r : BitVec 128)
    (result : Option (Nat × Spec.Gen.DigestFields)) (s : MachineState) : Prop :=
  match result with
  | none => s.pc=B.entry+268
  | some (i,f) =>
    let d := H (digestInput r v.msg i)
    s.pc=B.entry+124 ∧ Keep v s ∧ Admissible d ∧ Parsed d s ∧ f=Ver.Start.decodedDigest d

theorem trials (B : Blocks verifyImage) (H : Hash) {v : Inputs} {r : BitVec 128}
    (entry : B.entry=0x1000) (hashEntry : B.hn.entry=0x1138) {n : Nat} (fuel : Nat)
    (nonempty : 0 < fuel) (width : fuel ≤ 106) (endAligned : (n+fuel)%106=0) (limit : n+fuel ≤ 2^26)
    {s : MachineState} (ready : Ready B v r n s) : ∃ t,
      Run H verifyImage s t (382*fuel) (Spec.qtrace H (groupSearch v r n fuel)) ∧
      SearchEnd B v H r (Spec.eval H (groupSearch v r n fuel)) t := by
  induction fuel generalizing n s with
  | zero => omega
  | succ k ih =>
    obtain ⟨t,rt,pt,kt,frame,ret,parsed⟩ := once B H ready
    rw [entry] at pt
    change t.pc=0x1078 at pt
    by_cases adm : Admissible (H (digestInput r v.msg n))
    · rw [if_pos adm] at ret
      obtain ⟨u,su,pu,usp,um⟩ := DigestBlocks.accepted t pt ret
      have final := rt.cat (Run.steps (H:=H) su)
      have fields := (parsed adm).move (fun a _ => um a)
      refine ⟨u,?_,?_⟩
      · simpa only [groupSearch,Spec.search,Spec.qtrace_ask_bind,Spec.parseDigest_bridge,if_pos adm,
          Spec.qtrace_pure,List.append_nil] using (final.le (show 364+3 ≤ 382*(k+1) by omega))
      · simp only [groupSearch,Spec.search,Spec.eval_bind,Spec.eval_ask,Spec.parseDigest_bridge,if_pos adm,
          Spec.eval_pure,SearchEnd]
        exact ⟨entry ▸ pu,kt.same ⟨usp,um⟩,adm,fields,rfl⟩
    · rw [if_neg adm] at ret
      have miss : t.getReg .x10 ≠ 0 := by rw [ret]; decide
      have low : ((t.getMem 256+256) >>> 8) % 106 = BitVec.ofNat 64 ((n+1)%106) := by
        rw [frame.head,DigestBlocks.tag_next,DigestBlocks.tag_low (n+1) (by omega)]
      cases k with
      | zero =>
        have last : ((t.getMem 256+256) >>> 8) % 106 = 0 := by rw [low,endAligned]; rfl
        obtain ⟨u,su,pu⟩ := DigestBlocks.exhausted t pt miss last
        refine ⟨u,?_,?_⟩
        · have step : Run H verifyImage t u 14 [] := ⟨11,14,.of_steps su,by decide,le_rfl⟩
          have full := (rt.cat step).le (show 364+14 ≤ 382*1 by decide)
          simpa only [groupSearch,Spec.search,Spec.qtrace_ask_bind,Spec.parseDigest_bridge,if_neg adm,
            Spec.qtrace_pure,List.append_nil] using full
        · simp only [groupSearch,Spec.search,Spec.eval_bind,Spec.eval_ask,Spec.parseDigest_bridge,if_neg adm,
            Spec.eval_pure,SearchEnd]
          exact entry ▸ pu
      | succ k =>
        have rem : (n+1)%106 ≠ 0 := by omega
        have next : ((t.getMem 256+256) >>> 8) % 106 ≠ 0 := by
          rw [low]; intro hz
          have h := congrArg BitVec.toNat hz
          change ((n+1)%106)%2^64 = 0 at h
          omega
        obtain ⟨u,su,pu,sp,mem⟩ := DigestBlocks.again t pt miss next
        obtain ⟨a,sa,pa,ax,al,ar,asp,am⟩ := DigestBlocks.hash_args u pu
        have ku : Keep v u := by
          apply kt.frame sp
          intro x hx
          have ne : x ≠ 256 := by
            rintro rfl
            rcases hx with hx|hx|hx <;> (revert hx; decide)
          rw [mem,if_neg ne]
        have nextReady : Ready B v r (n+1) a := ⟨ku.same ⟨asp,am⟩,
          (frame.next mem).move (fun i _ _=>am i),hashEntry ▸ pa,ax,al,entry ▸ ar⟩
        obtain ⟨b,rb,post⟩ := ih (n:=n+1) (by omega) (by omega) (by omega) (by omega) nextReady
        have step : Run H verifyImage t u 15 [] := ⟨12,15,.of_steps su,by decide,le_rfl⟩
        have full := (((rt.cat step).cat (Run.steps (H:=H) sa)).cat rb).le
          (show 364+15+3+382*(k+1) ≤ 382*(k+1+1) by omega)
        refine ⟨b,?_,?_⟩
        · simpa only [groupSearch,Spec.search,Spec.qtrace_ask_bind,Spec.parseDigest_bridge,if_neg adm,
            List.append_nil,List.singleton_append] using full
        · simpa only [groupSearch,Spec.search,Spec.eval_bind,Spec.eval_ask,Spec.parseDigest_bridge,if_neg adm]
            using post

end ShrincsGolfCandidate.BigRung.M.Grouped.DigestRun
#print axioms ShrincsGolfCandidate.BigRung.M.Grouped.DigestRun.trials
