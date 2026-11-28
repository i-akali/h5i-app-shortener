import H5iAppShortenerKernel
import Schema
import H5iAppLib
open Aeneas Aeneas.Std Result Aeneas.Std.WP h5i_app_shortener_kernel h5i_app_shortener_kernel.Schema H5iAppLib

-- `step*` specs for every `==` and `clone` the kernel derives.
h5i_derive_all

/-! Spike: a table keyed by text. If this builds, the generated put/delete
lemmas work for a `Vec<u8>` key, and slug uniqueness follows from `put`. -/

namespace h5i_app_shortener_kernel.Spike

/-- Putting a link keeps slugs distinct: the shortener's INV-01 for one write. -/
theorem put_keeps_slugs_unique (v : alloc.vec.Vec Link) (x : Link)
    (h : v.length < Usize.max) (hu : (v.val.map (·.slug)).Nodup) :
    Link.put v x ⦃ v' => (v'.val.map (·.slug)).Nodup ⦄ := by
  apply WP.spec_mono (Link.put_spec v x h)
  intro v' hv'
  rw [hv']
  exact nodup_upsert (fun y => y.slug) x hu

/-- Deleting a slug removes every link with it. -/
theorem del_removes (v : alloc.vec.Vec Link) (slug : alloc.vec.Vec U8) :
    Link.del v slug ⦃ v' => ∀ y ∈ v'.val, y.slug ≠ slug ⦄ := by
  apply WP.spec_mono (Link.del_spec v slug)
  intro v' hv' y hy
  rw [hv'] at hy
  simpa using (List.mem_filter.1 hy).2

end h5i_app_shortener_kernel.Spike
