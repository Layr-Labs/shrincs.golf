import ShrincsGolfCandidate.Caps2833.Forest.GuardBank

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Signer OracleComp OracleSpec WotsRank.Machine F5Caps2833.Address
open F5_2871.Machine.Base F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
attribute [local irreducible] Signer.batch groupValues PacketModel.node
structure LoopOutput (entry:MachineState) (sk:SecretKey) (d:Decoded) (r:Fin 12) (g n:Nat)
    (s t:MachineState) (pool:Array Nat) (c:ExecCost):Prop where
  post:Ready entry sk d r (g+n) t pool
  frame:MemEqOutside wide s t
  calls:c.calls=258*n
  blocks:c.blocks=258*n
  cycles:c.cycles≤5038000*n
  order:c.steps≤c.cycles

theorem group_loop (entry:MachineState) (sk:SecretKey) (d:Decoded) (r:Fin 12) (n g:Nat) (room:g+n≤groups r)
    (s:MachineState) (pool:Array Nat) (env:Ready entry sk d r g s pool) :
    SimRun signImage s ((List.range' g n).foldlM (issue sk d r) pool) (3505000*n)
      (fun t vals c=>LoopOutput entry sk d r g n s t vals c):=by
  induction n generalizing g s pool with
  | zero=>
    apply (SimRun.of_steps_val pool (Steps.refl (image:=signImage) s)).conseq (by decide)
    rintro u a c ⟨rfl,rfl,rfl⟩ _;exact ⟨env,MemEqOutside.refl _ _,rfl,rfl,by decide,by decide⟩
  | succ n ih=>
    have gg:groups r≤8:=by unfold groups;split <;>decide
    let k:Fin 8:=⟨g,by omega⟩
    have here:s.pc=0x10b8#64:=by rw [env.pc,if_neg (by omega)]
    have first:=group_run s sk r (flat d.position) k here env.control env.key env.rom
    have mapped:=first.map (fun xs=>pool++groupValues xs)
    rw [map_eq_bind_pure_comp] at mapped
    change SimRun signImage s (issue sk d r pool g) _ _ at mapped
    have block:=mapped.bind (ideal₂:=fun a=>(List.range' (g+1) n).foldlM (issue sk d r) a) (m₂:=3505000*n)
      (P₂:=fun u _ _ t vals c=>LoopOutput entry sk d r (g+1) n u t vals c) (fun u a c h _=>by
        obtain ⟨xs,pr,rfl⟩:=h;exact ih (g+1) (by omega) u _ (ready_next env pr))
    rw [List.range'_succ,List.foldlM_cons]
    apply block.conseq (by omega)
    rintro t vals c ⟨u,a,c1,c2,⟨xs,p,rfl⟩,_,q,_,rfl⟩ _
    have idx:g+1+n=g+(n+1):=by omega
    obtain ⟨ready,frame,calls,blocks,cyc,ord⟩:=q
    have a1:=p.calls;have a2:=p.blocks;have a3:=p.limit;have a4:=p.order
    exact ⟨idx ▸ ready,(widen k p.frame).trans frame,by dsimp [ExecCost.add];omega,by dsimp [ExecCost.add];omega,
      by dsimp [ExecCost.add];omega,by dsimp [ExecCost.add];omega⟩
#print axioms group_loop
end ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardFill
