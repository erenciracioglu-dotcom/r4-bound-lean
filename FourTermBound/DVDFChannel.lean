module

public import FourTermBound.DVDFOneComponent

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
variable {α δ : Type} [DecidableEq α] [DecidableEq δ]
  {m : Measure α} {n : Measure δ} {K : δ → Measure α}
  {x : α} {y : δ}

omit [DecidableEq α] [DecidableEq δ] in
lemma swap_mass (m : Measure α) (n : Measure δ) (f : α → δ → ℝ) :
    mass m (fun x => mass n (f x)) = mass n (fun y => mass m (fun x => f x y)) := by
  simp only [mass,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq α] in
lemma mass_add (m : Measure α) (f g : α → ℝ) :
    mass m (fun x => f x+g x) = mass m f + mass m g := by
  simp only [mass,mul_add,sum_add_distrib]

omit [DecidableEq α] in
lemma mass_right (m : Measure α) (f : α → ℝ) (a : ℝ) :
    mass m (fun x => f x*a) = mass m f * a := by
  simp only [mass,sum_mul,mul_assoc]

omit [DecidableEq α] in
lemma equality (m : Measure α) {f g : α → ℝ} (he : ∀ x ∈ m.atoms, f x = g x) :
    mass m f = mass m g :=
  sum_congr rfl fun x hx => congrArg (m.mass x * ·) (he x hx)

lemma Full.read_center (h : Full m) (hx : x ∈ m.atoms) (f : α → ℝ) :
    mass m (fun a => f a*kernel m x a) = f x-mass m f := by
  have he a (ha : a ∈ m.atoms) :
      m.mass a*(f a*kernel m x a) = m.mass a*(spike m x a*f a)-m.mass a*f a := by
    rw [kernel,ite_eq_left (And.intro hx ha)]
    ring
  rw [mass,sum_congr rfl he,sum_sub_distrib]
  exact congrArg (· - mass m f) (h.spike_read hx f)

structure Channel (m : Measure α) (n : Measure δ) (K : δ → Measure α) : Prop where
  site : Full m
  path : Full n
  row : ∀ y ∈ n.atoms, Full (K y)
  support : ∀ y ∈ n.atoms, (K y).atoms ⊆ m.atoms
  preserve : ∀ f, mass n (fun z => mass (K z) f) = mass m f

lemma Channel.read (h : Channel m n K) (hx : x ∈ m.atoms) (hy : y ∈ n.atoms) :
    mass n (fun u => mass (K u) (kernel m x)*kernel n y u)+1 =
      mass (K y) (spike m x) := by
  rw [h.path.read_center hy,h.preserve,h.site.center,sub_zero]
  have hh : mass (K y) (fun _ => 1) = 1 := by simpa only [mass,mul_one] using (h.row y hy).unit
  conv_lhs => rhs; rw [← hh]
  rw [← mass_add]
  exact equality _ fun a ha => by
    rw [kernel,ite_eq_left (And.intro hx (h.support y hy ha)),sub_add_cancel]


end DF.Tensor
end FourTerm
