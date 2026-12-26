module

public import FourTermBound.DVQuantize

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


namespace Dyadic

variable {n r : ℕ}

def fst (n r : ℕ) : Pt (n+r) →+ Pt n where
  toFun v i := v (Fin.castAdd r i)
  map_zero' := rfl
  map_add' _ _ := rfl

def snd (n r : ℕ) : Pt (n+r) →+ Pt r where
  toFun v j := v (Fin.natAdd n j)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma pair_inj {x y : Pt (n+r)} (h : fst n r x = fst n r y) (g : snd n r x = snd n r y) :
    x = y := by
  funext i
  cases i using Fin.addCases with
  | left j => exact congrFun h j
  | right j => exact congrFun g j

def lifted (A : Fin r → Pt n →+ ℝ) (x : Pt n) :=
  Fin.append x (fun j => ⌊A j x⌋)

@[simp] lemma fst_lifted (A : Fin r → Pt n →+ ℝ) (x : Pt n) :
    fst n r (lifted A x) = x := by funext i; simp [fst,lifted]

@[simp] lemma snd_lifted (A : Fin r → Pt n →+ ℝ) (x : Pt n) (j : Fin r) :
    snd n r (lifted A x) j = ⌊A j x⌋ := by simp [snd,lifted]

def spatial (I : Box) (r : ℕ) (i : Fin I.n) : Pt (I.n+r) →+ ℝ where
  toFun v := fst I.n r v i / I.H i
  map_zero' := by simp
  map_add' _ _ := by simp [add_div]

def residual (A : Fin r → Pt n →+ ℝ) (j : Fin r) : Pt (n+r) →+ ℝ where
  toFun v := A j (fst n r v) - snd n r v j
  map_zero' := by simp
  map_add' _ _ := by simp; ring

def tests (I : Box) (A : Fin r → Pt I.n →+ ℝ) :
    Fin (I.n+r) → Pt (I.n+r) →+ ℝ := Fin.append (spatial I r) (residual A)

variable {I : Box} {ε : ℝ}

lemma tests_unit (A : Fin r → Pt I.n →+ ℝ) {x : Pt I.n} (h : x ∈ I.sites)
    (i : Fin (I.n+r)) : Unit (tests I A i (lifted A x)) := by
  cases i using Fin.addCases with
  | left j =>
    simp only [tests,Fin.append_left,spatial,AddMonoidHom.coe_mk,ZeroHom.coe_mk,fst_lifted]
    have hh := (I.mem x).mp h j
    have h₁ : 0 < (I.H j:ℝ) := by exact_mod_cast I.pos j
    refine ⟨div_nonneg (by exact_mod_cast hh.1) h₁.le,(div_lt_one h₁).mpr ?_⟩
    exact_mod_cast hh.2
  | right j =>
    simp only [tests,Fin.append_right,residual,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
      fst_lifted,snd_lifted]
    exact ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩

lemma test_limits (A : Fin r → Pt I.n →+ ℝ) (z : Pt (I.n+r))
    (h : ∀ i, |tests I A i z| ≤ ε) :
    (∀ i, |(fst I.n r z i:ℝ)| ≤ ε*I.H i) ∧
    (∀ j, |A j (fst I.n r z)-snd I.n r z j| ≤ ε) := by
  constructor
  · intro i
    have he := h (Fin.castAdd r i)
    have hi : 0 < (I.H i:ℝ) := by exact_mod_cast I.pos i
    rw [tests,Fin.append_left] at he
    change |(fst I.n r z i:ℝ)/I.H i| ≤ ε at he
    rwa [abs_div,abs_of_pos hi,div_le_iff₀ hi] at he
  · intro j
    have he := h (Fin.natAdd I.n j)
    rw [tests,Fin.append_right] at he
    exact he

lemma unique_rounding {x : ℝ} {i j : ℤ} (hi : |x-i| ≤ ε) (hj : |x-j| ≤ ε)
    (he : ε ≤ 1/10) : i = j := by
  rcases abs_le.mp hi with ⟨hi,hi'⟩
  rcases abs_le.mp hj with ⟨hj,hj'⟩
  have h₁ : i < j+1 := by exact_mod_cast (show (i:ℝ) < j+1 by linarith)
  have h₂ : j < i+1 := by exact_mod_cast (show (j:ℝ) < i+1 by linarith)
  omega

end Dyadic

def shiftLoss (D : ℕ) (ε : ℝ) : ℝ := D * log (4*((D:ℝ)+1)/ε)

structure SmallShifts (I : Box) {r : ℕ} (A : Fin r → Pt I.n →+ ℝ)
    (ε : ℝ) (J : Box) (h : Pt J.n →+ Pt I.n) (b : Pt J.n →+ Pt r) : Prop where
  dim : J.n ≤ I.n + r
  volume : I.volume - shiftLoss (I.n+r) ε ≤ J.volume
  injective : Set.InjOn h (J.sites : Set (Pt J.n))
  small : ∀ v ∈ J.sites, ∀ i, |(h v i:ℝ)| ≤ ε * I.H i
  approximates : ∀ v ∈ J.sites, ∀ j, |A j (h v) - b v j| ≤ ε

/-- DK (2) with equal resolutions, in consecutive nonnegative coordinates.
The application to allowed centers works for these one-sided boxes as well. -/
theorem small_shifts (I : Box) {r : ℕ} (A : Fin r → Pt I.n →+ ℝ)
    {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1/10) :
    ∃ (J : Box) (h : Pt J.n →+ Pt I.n) (b : Pt J.n →+ Pt r), SmallShifts I A ε J h b := by
  have hl : Function.Injective (Dyadic.lifted A) := by
    intro x y e
    simpa using congrArg (Dyadic.fst I.n r) e
  have h₁ : (I.sites.image (Dyadic.lifted A)).Nonempty :=
    (card_pos.mp I.card_pos).image _
  have h₂ : ∀ z ∈ I.sites.image (Dyadic.lifted A), ∀ i, Dyadic.Unit (Dyadic.tests I A i z) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact Dyadic.tests_unit A hx
  obtain ⟨J,L,hd,hin,hc,hb⟩ := Dyadic.lattice h₁ (Dyadic.tests I A) h₂ hε
  rw [card_image_of_injective _ hl] at hc
  have good (v) (hv : v ∈ J.sites) := Dyadic.test_limits A (L v) (hb v hv)
  refine ⟨J,(Dyadic.fst I.n r).comp L,(Dyadic.snd I.n r).comp L,hd,
    Dyadic.lattice_cost hε (by linarith only [he]) hc,?_,fun v hv => (good v hv).1,
    fun v hv => (good v hv).2⟩
  intro u hu v hv e
  apply hin
  have eq : Dyadic.fst I.n r (L u) = Dyadic.fst I.n r (L v) := e
  apply Dyadic.pair_inj eq
  funext i
  have he₁ := (good u hu).2 i
  rw [eq] at he₁
  exact Dyadic.unique_rounding he₁ ((good v hv).2 i) he

end FourTerm
