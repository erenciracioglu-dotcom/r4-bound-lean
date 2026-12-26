module

public import FourTermBound.DVMeans

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Integral
open Grid
variable {α β : Type}

open Filter Topology
variable [AddCommGroup α] {f g : α → ℂ}

abbrev Index (α : Type) := Finset α × ℕ

def mean (p : Index α) := (Mean.approximate p.1 (p.2+1) (Nat.succ_pos _)).choose

def limit (α : Type) : Ultrafilter (Index α) := Ultrafilter.of atTop

def take (f : α → ℂ) := limUnder (limit α) fun p => (mean p).fn f

def finite (f : α → ℂ) := ∃ r : ℝ, ∀ x, ‖f x‖ ≤ r

lemma tend (h : finite f) :
    Tendsto (fun p : Index α => (mean p).fn f) (limit α) (𝓝 (take f)) := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall (0:ℂ) r).ultrafilter_le_nhds
    ((limit α).map (fun p => (mean p).fn f))
    (by
      rw [Ultrafilter.coe_map,le_principal_iff,Filter.mem_map]
      apply mem_of_superset univ_mem
      intro p _
      rw [Set.mem_preimage,Metric.mem_closedBall,dist_zero_right]
      exact (mean p).cap hr)
  rw [Ultrafilter.coe_map] at hx
  have ht : Tendsto (fun p : Index α => (mean p).fn f) (limit α) (𝓝 x) := hx
  rw [take,ht.limUnder_eq]
  exact ht

omit [AddCommGroup α] in
lemma finite.const (z : ℂ) : finite (fun _ : α => z) := ⟨‖z‖,fun _ => le_rfl⟩

omit [AddCommGroup α] in
lemma finite.add (h : finite f) (k : finite g) : finite (fun x => f x + g x) := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨s,hs⟩ := k
  exact ⟨r+s,fun x => (norm_add_le _ _).trans (add_le_add (hr x) (hs x))⟩

omit [AddCommGroup α] in
lemma finite.sub (h : finite f) (k : finite g) : finite (fun x => f x - g x) := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨s,hs⟩ := k
  exact ⟨r+s,fun x => (norm_sub_le _ _).trans (add_le_add (hr x) (hs x))⟩

omit [AddCommGroup α] in
lemma finite.mul (h : finite f) (k : finite g) : finite (fun x => f x * g x) := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨s,hs⟩ := k
  exact ⟨r*s,fun x => (norm_mul _ _).trans_le
    (mul_le_mul (hr x) (hs x) (norm_nonneg _) ((norm_nonneg _).trans (hr x)))⟩

lemma const (z : ℂ) : take (fun _ : α => z) = z := by
  apply Tendsto.limUnder_eq
  simp only [Mean.const]
  exact tendsto_const_nhds

lemma add (hf : finite f) (hg : finite g) : take (fun x => f x + g x) = take f + take g := by
  apply Tendsto.limUnder_eq
  simp only [Mean.add]
  exact (tend hf).add (tend hg)

lemma sub (hf : finite f) (hg : finite g) : take (fun x => f x - g x) = take f - take g := by
  apply Tendsto.limUnder_eq
  simp only [Mean.sub]
  exact (tend hf).sub (tend hg)

lemma mul (z : ℂ) (hf : finite f) : take (fun x => z * f x) = z * take f := by
  apply Tendsto.limUnder_eq
  simp only [Mean.mul]
  exact tendsto_const_nhds.mul (tend hf)

lemma dom (hf : finite f) (hg : finite g) (h : ∀ x, ‖f x‖ ≤ (g x).re) :
    ‖take f‖ ≤ (take g).re := by
  apply le_of_tendsto_of_tendsto (tend hf).norm (Complex.continuous_re.continuousAt.tendsto.comp
    (tend hg))
  exact Eventually.of_forall fun p => (mean p).dom f g h

lemma cap {r : ℝ} (h : ∀ x, ‖f x‖ ≤ r) : ‖take f‖ ≤ r :=
  le_of_tendsto (tend (show finite f from ⟨r,h⟩)).norm
    (Eventually.of_forall fun p => (mean p).cap h)

lemma translate (hf : finite f) (s : α) : take (fun x => f (x+s)) = take f := by
  obtain ⟨r,hr⟩ := hf
  let g := fun x => f (x+s)
  apply sub_eq_zero.mp
  by_contra hn
  have he := norm_pos_iff.mpr hn
  let ε := ‖take g-take f‖/2
  have hε : 0 < ε := half_pos he
  obtain ⟨n,hn'⟩ := exists_nat_gt (2*r/ε)
  have hh := ((tend (show finite g from ⟨r,fun _ => hr _⟩)).sub
    (tend (show finite f from ⟨r,hr⟩))).norm.eventually_const_le (half_lt_self he)
  have he' := (eventually_ge_atTop (({s},n) : Index α)).filter_mono (Ultrafilter.of_le _)
  obtain ⟨p,hp,hp'⟩ := (hh.and he').exists
  have hs : s ∈ p.1 := hp'.1 (mem_singleton_self _)
  have ha : n ≤ p.2 := hp'.2
  have hb := (Mean.approximate p.1 (p.2+1) (Nat.succ_pos _)).choose_spec s hs f r hr
  have hl : ε ≤ 2*r/((p.2+1:ℕ):ℝ) := hp.trans hb
  have ht := (le_div_iff₀ (by positivity)).mp hl
  rw [mul_comm,← le_div_iff₀ hε] at ht
  exact hn'.not_ge ((Nat.cast_le.mpr (by omega : n ≤ p.2+1)).trans ht)

end Integral
end FourTerm
