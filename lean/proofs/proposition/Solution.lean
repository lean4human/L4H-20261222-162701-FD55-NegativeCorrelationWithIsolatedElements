import Target
import Ratios

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨⟨corrCore,corrIsolates,corrX,corrY,corrZ,corrW,corrWitness⟩,?_⟩
  intro α _ _ s B x y z w h
  obtain ⟨he,hi⟩ := fourEndpoints h
  exact ⟨he,hi,fourWithIsolatesRatios h⟩
