import Levi.HolomorphicCollar
import Levi.ManuscriptCollar

/-! # Reduction of Theorem B to one slope, using Proposition 7.1 -/
namespace Levi.CP2.Manuscript

theorem theoremB_of_one_slope (ext : OneSlopeExtension) : SmoothNonexistence :=
  theoremB_of_collar_and_one_slope proposition_7_1 ext

end Levi.CP2.Manuscript
