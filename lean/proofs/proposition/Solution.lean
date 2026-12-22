-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.StatisticalMechanics.ParticleProcesses.KrapivskyPlakhovConsensusRefutation
import Batteries.Tactic.OpenPrivate

open D5.S3.StatisticalMechanics.ParticleProcesses.KrapivskyPlakhovConsensusRefutation (claim result)

open private ReachesConsensus run from Target
open private KrapivskyPlakhovConsensusRefutation.ReachesConsensus
  KrapivskyPlakhovConsensusRefutation.run
  from D5.S3.StatisticalMechanics.ParticleProcesses.KrapivskyPlakhovConsensusRefutation

/-- The two copies of the averaging dynamics agree step by step. -/
private theorem run_eq (G : SimpleGraph (Fin 8)) (ω : ℕ → Fin 12 → G.edgeSet)
    (x : Fin 8 → ℝ) : ∀ n, run ω x n = KrapivskyPlakhovConsensusRefutation.run ω x n
  | 0 => rfl
  | n + 1 => by
    rw [run, KrapivskyPlakhovConsensusRefutation.run, run_eq G ω x n]
    rfl

private theorem reaches_iff (G : SimpleGraph (Fin 8)) (x : Fin 8 → ℝ)
    (ω : ℕ → Fin 12 → G.edgeSet) :
    ReachesConsensus x ω ↔ KrapivskyPlakhovConsensusRefutation.ReachesConsensus x ω := by
  unfold ReachesConsensus KrapivskyPlakhovConsensusRefutation.ReachesConsensus
  simp only [run_eq]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro hTarget
  refine result ?_
  unfold claim
  intro G hConnected hNoUpstreamCube x hGeneralPosition
  unfold wishpool_target_prop at hTarget
  have h := hTarget G hConnected ?cube x hGeneralPosition
  case cube =>
    rintro ⟨f, hf⟩
    apply hNoUpstreamCube
    refine ⟨f, ?_⟩
    intro u v hAdj
    apply hf u v
    -- Both adjacency definitions reduce to the same predicate on the three bits.
    rcases u with ⟨a, b, c, ⟨⟩⟩
    rcases v with ⟨a', b', c', ⟨⟩⟩
    with_unfolding_all exact hAdj
  have hEvent : {ω | ReachesConsensus x ω} =
      {ω | KrapivskyPlakhovConsensusRefutation.ReachesConsensus x ω} :=
    Set.ext fun ω => reaches_iff G x ω
  rw [hEvent] at h
  exact h
