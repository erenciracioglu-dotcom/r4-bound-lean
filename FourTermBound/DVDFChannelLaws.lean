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
variable {α δ : Type} [DecidableEq α] [DecidableEq δ]
  {m : Measure α} {n : Measure δ} {K : δ → Measure α}
  {x : α} {y : δ}

lemma spike_swap (m : Measure α) (x a : α) : spike m x a = spike m a x := by
  by_cases h : a = x
  · rw [h]
  simp [spike,h,Ne.symm h]

lemma Full.read_one (h : Full m) (hx : x ∈ m.atoms) : mass m (spike m x) = 1 := by
  simpa only [mul_one] using h.spike_read hx (fun _ => 1)

omit [DecidableEq δ] in
lemma Channel.sum_site (h : Channel m n K) (hy : y ∈ n.atoms) :
    mass m (fun x => mass (K y) (spike m x)) = 1 := by
  rw [swap_mass m (K y) (spike m)]
  have he (a) (ha : a ∈ (K y).atoms) : mass m (fun x => spike m x a) = 1 := by
    simp_rw [spike_swap m _ a]
    exact h.site.read_one (h.support _ hy ha)
  exact (equality _ he).trans (by simpa only [mass,mul_one] using (h.row _ hy).unit)

omit [DecidableEq δ] in
lemma Channel.sum_path (h : Channel m n K) (hx : x ∈ m.atoms) :
    mass n (fun y => mass (K y) (spike m x)) = 1 := by
  rw [h.preserve,h.site.read_one hx]

lemma Channel.nonneg (h : Channel m n K) (hx : x ∈ m.atoms) (hy : y ∈ n.atoms) :
    0 ≤ mass n (fun u => mass (K u) (kernel m x)*kernel n y u)+1 := by
  rw [h.read hx hy,mass]
  exact sum_nonneg fun a ha => mul_nonneg ((K y).pos _ ha) (spike_pos _ _ _)

lemma Channel.price (h : Channel m n K) (hx : x ∈ m.atoms) (hy : y ∈ n.atoms)
    {C : ℝ} (hc : 1 ≤ C) (he : (m.mass x)⁻¹ ≤ C) :
    |mass n (fun u => mass (K u) (kernel m x)*kernel n y u)| ≤ C := by
  have ht : mass (K y) (spike m x) ≤ C := by
    apply (mass_le _ (g:=fun _ => C) fun a _ => ?_).trans
    · rw [mass,← sum_mul,(h.row _ hy).unit,one_mul]
    rw [spike]
    split
    · exact he
    exact zero_le_one.trans hc
  rw [← h.read hx hy] at ht
  rw [abs_le]
  constructor <;> linarith only [hc,ht,h.nonneg hx hy]


end DF.Tensor
end FourTerm
