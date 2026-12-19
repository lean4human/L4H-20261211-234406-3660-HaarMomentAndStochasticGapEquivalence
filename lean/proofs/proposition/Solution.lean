import Target
import RealPairing

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  exact BS.no_gap ((h BS.pattern (fun _ => false) 1 le_rfl BS.joined BS.size_ok).mpr BS.stochastic_ok)
