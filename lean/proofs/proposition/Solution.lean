-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.StatisticalMechanics.ParticleProcesses.KrapivskyPlakhovConsensusRefutation

open D5.S3.StatisticalMechanics.ParticleProcesses.KrapivskyPlakhovConsensusRefutation (claim result)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro hTarget
  refine result ?_
  unfold claim
  unfold wishpool_target_prop at hTarget
  intro G hConnected hNoUpstreamCube x hGeneralPosition
  -- The general-position condition, tape law, and consensus event agree by reduction.
  with_unfolding_all refine hTarget G hConnected ?_ x hGeneralPosition
  rintro ⟨f, hf⟩
  apply hNoUpstreamCube
  refine ⟨f, ?_⟩
  intro u v hAdj
  apply hf u v
  -- Both adjacency definitions reduce to the same predicate on the three bits.
  rcases u with ⟨a, b, c, ⟨⟩⟩
  rcases v with ⟨a', b', c', ⟨⟩⟩
  with_unfolding_all exact hAdj
