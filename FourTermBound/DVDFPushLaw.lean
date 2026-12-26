module

public import FourTermBound.DVDFChannel

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
variable {α δ : Type} [DecidableEq δ] {m : Measure α} {f : α → δ}

def push (m : Measure α) (f : α → δ) : Measure δ where
  atoms := m.atoms.image f
  mass y := ∑ x ∈ m.atoms with f x = y, m.mass x
  pos _ _ := sum_nonneg fun x hx => m.pos x (mem_filter.mp hx).1

lemma push_mass (m : Measure α) (f : α → δ) (g : δ → ℝ) :
    mass (push m f) g = mass m (fun x => g (f x)) := by
  unfold mass
  simp only [push,sum_mul]
  apply Eq.trans _ (sum_fiberwise_of_maps_to
    (show ∀ x ∈ m.atoms, f x ∈ m.atoms.image f from fun x hx => mem_image_of_mem f hx)
    (fun x => m.mass x * g (f x)))
  apply sum_congr rfl
  intro y _
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

lemma Full.push (h : Full m) (f : α → δ) : Full (Tensor.push m f) := by
  constructor
  · have he := push_mass m f (fun _ => 1)
    simpa only [mass,mul_one,h.unit] using he
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact sum_pos' (fun a ha => m.pos _ (mem_filter.mp ha).1)
    ⟨x,mem_filter.mpr ⟨hx,rfl⟩,h.pos _ hx⟩


end DF.Tensor
end FourTerm
