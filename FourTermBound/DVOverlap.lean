module

public import FourTermBound.DVProductBound

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Pack
open Grid
open scoped ComplexConjugate
variable {n : ℕ} {I : Box} {r : ℝ}

def padded (I : Box) := Fintype.piFinset fun i => Ico (-(I.H i:ℤ)) (2*(I.H i:ℤ))
def Fits (I : Box) (s : Pt I.n) := ∀ i, |s i| ≤ I.H i
variable {s s' : Pt I.n}

lemma padding (I : Box) : (padded I).card = 3^I.n * I.sites.card := by
  rw [padded,Fintype.card_piFinset,I.card]
  have he (i : Fin I.n) : (Ico (-(I.H i:ℤ)) (2*(I.H i:ℤ))).card = 3*I.H i := by
    rw [Int.card_Ico]
    omega
  simp only [he,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

lemma present (I : Box) : (padded I).Nonempty :=
  card_pos.mp (by rw [padding]; exact Nat.mul_pos (by positivity) I.card_pos)

lemma inside {x : Pt I.n} (hs : Fits I s) (hx : x+s ∈ I.sites) : x ∈ padded I := by
  rw [padded,Fintype.mem_piFinset]
  intro i
  have h := (I.mem _).mp hx i
  rw [Pi.add_apply] at h
  have h' := abs_le.mp (hs i)
  rw [mem_Ico]
  omega

lemma translate_sum (hs : Fits I s) (f : Pt I.n → ℂ) :
    (∑ x ∈ padded I, if x+s ∈ I.sites then f (x+s) else 0) = ∑ x ∈ I.sites, f x := by
  rw [← sum_filter]
  apply sum_bij' (fun x _ => x+s) (fun x _ => x-s)
  · exact fun _ h => (mem_filter.mp h).2
  · intro x hx
    have h : x-s+s ∈ I.sites := by rwa [sub_add_cancel]
    exact mem_filter.mpr ⟨inside hs h,h⟩
  · exact fun _ _ => add_sub_cancel_right _ _
  · exact fun _ _ => sub_add_cancel _ _
  · exact fun _ _ => rfl

def lo (s s' : Pt n) (i : Fin n) := max (-s i) (-s' i)
def hi (I : Box) (s s' : Pt I.n) (i : Fin I.n) := min (I.H i-s i) (I.H i-s' i)

lemma overlap (hs : Fits I s) (s' : Pt I.n) :
    ((padded I).filter fun x => x+s ∈ I.sites ∧ x+s' ∈ I.sites) =
      Fintype.piFinset fun i => Ico (lo s s' i) (hi I s s' i) := by
  ext x
  rw [mem_filter,Fintype.mem_piFinset]
  constructor
  · rintro ⟨_,h₁,h₂⟩ i
    have h := (I.mem _).mp h₁ i
    have h' := (I.mem _).mp h₂ i
    rw [Pi.add_apply] at h h'
    rw [lo,hi,mem_Ico]
    omega
  · intro h
    have he (i) : (0 ≤ (x+s) i ∧ (x+s) i < I.H i) ∧
        (0 ≤ (x+s') i ∧ (x+s') i < I.H i) := by
      have ha := h i
      rw [lo,hi,mem_Ico] at ha
      rw [Pi.add_apply,Pi.add_apply]
      omega
    have hx := (I.mem _).mpr (fun i => (he i).1)
    exact ⟨inside hs hx,hx,(I.mem _).mpr (fun i => (he i).2)⟩

def localWave (I : Box) (s : Pt I.n) (P : Pt I.n → ℝ) (x : Pt I.n) : ℂ :=
  if x+s ∈ I.sites then wave (P x) else 0

lemma local_cap (I : Box) (s : Pt I.n) (P : Pt I.n → ℝ) (x : Pt I.n) :
    ‖localWave I s P x‖ ≤ 1 := by unfold localWave; split <;> simp

theorem overlap_bound (hs : Fits I s) {P P' : Pt I.n → ℝ} {c : ℝ} {v : Vec I.n}
    (he : ∀ x, P x - P' x = form c v x) :
    ‖cavg (padded I) (fun x => localWave I s P x * conj (localWave I s' P' x))‖ *
      load I v ≤ 1 := by
  have hh (i : Fin I.n) : (Ico (lo s s' i) (hi I s s' i)).card ≤ I.H i := by
    rw [Int.card_Ico,lo,hi]
    omega
  have ha (x : Pt I.n) : localWave I s P x * conj (localWave I s' P' x) =
      if x+s ∈ I.sites ∧ x+s' ∈ I.sites then wave (form c v x) else 0 := by
    by_cases h : x+s ∈ I.sites <;> by_cases h' : x+s' ∈ I.sites <;>
      simp [localWave,h,h',← he,wave.sub]
  have hp : 0 < ((padded I).card:ℝ) := by exact_mod_cast card_pos.mpr (present I)
  simp_rw [cavg,ha]
  rw [← sum_filter,overlap hs,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
    div_mul_eq_mul_div,div_le_iff₀ hp,one_mul,padding]
  exact (product_bound hh c v).trans (Nat.cast_le.mpr
    (Nat.le_mul_of_pos_left _ (by positivity)))

end Pack
end FourTerm
