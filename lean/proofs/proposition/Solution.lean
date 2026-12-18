import Target
import TelveenusUnitCount

theorem wishpool_solution : wishpool_target_prop := by
  intro p e hp he
  exact TelveenusUnits.count p e hp he
