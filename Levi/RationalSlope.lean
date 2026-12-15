import Levi.ExtensionCriteria
import Levi.TenGlobal

/-! # The single patch needed for Theorem B, via compact neighborhoods and dilations -/
namespace Levi.CP2.Manuscript

/-- Section 8. Tangency and connectedness are only needed for propagation
after finding the local expression. -/
theorem one_slope_extension : OneSlopeExtension :=
  fun _ hk _ ho _ hs _ hl _ => Ten.slope_germs hk ho hs hl

end Levi.CP2.Manuscript
