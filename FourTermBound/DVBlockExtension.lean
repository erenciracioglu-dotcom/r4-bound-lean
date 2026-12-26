module

public import FourTermBound.DVAxisExtension
public import FourTermBound.DVBandChange

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid CX
namespace DN.Stretch
variable {n m : ℕ} {E L : ℝ}



variable {x y a b : ℝ} {S : ℝ → Prop}


variable {N : ℕ} {V : Progressions n} {i : Fin n}


variable {M : ℕ}

def join (P : Vec n → Prop) (Q : Vec m → Prop) (z : Vec (n+m)) :=
  ∃ x y, P x ∧ Q y ∧ Fin.append x y = z

lemma Bridge.pairing {x y : Vec n} {u v : Vec m}
    {P : Vec n → Prop} {Q : Vec m → Prop} (h : Bridge P L x y)
    (k : Bridge Q L u v) : Bridge (join P Q) L (Fin.append x u) (Fin.append y v) :=
  h.append k (fun x u hx hu => ⟨x,u,hx,hu,rfl⟩)

lemma continuous_axis (J : Band a n) {x y : Vec n} (hx : x ∈ J.region)
    (hy : y ∈ J.region) (hL : 1 ≤ L) (hm : 4*L*(2/(M:ℝ)) ≤ exp (-a))
    (hc : ∀ i, |x i-y i| ≤ 2/(M:ℝ)) :
    Bridge (fun v => v ∈ J.region) L x y := by
  let S (i : Fin n) (t : ℝ) := J.left i ≤ t ∧ t ≤ (J.left+J.width) i
  have h₁ : ∀ i, S i (x i) := fun i => ⟨hx.1 i,hx.2 i⟩
  have h₂ : ∀ i, S i (y i) := fun i => ⟨hy.1 i,hy.2 i⟩
  have hh (i) : Choices (S i) L (x i) (y i) := by
    apply pick hL (fun _ hl hu => ⟨hl,hu.le⟩) (h₁ i) (h₁ i) (h₂ i)
    rw [Pi.add_apply,add_sub_cancel_left]
    exact (mul_le_mul_of_nonneg_left (hc i) (by positivity)).trans (hm.trans (J.lo i))
  exact weaken (together S h₁ h₂ hh) (fun _ hv => ⟨fun i => (hv i).1,fun i => (hv i).2⟩)

lemma discrete_axis {x y : Pt n} (hx : x ∈ V.support)
    (hy : y ∈ V.support) (hn : 1 ≤ (N:ℝ))
    (hd : ∀ i, 4*(N:ℝ)*|(x i:ℝ)-y i| ≤ V.len i) :
    Bridge (onProduct V) N (asReal x) (asReal y) := by
  have hu := (V.mem_support _).mp hx
  have hv := (V.mem_support _).mp hy
  have h₁ : ∀ i, onAxis V i (asReal x i) := fun i => ⟨_,hu i,rfl⟩
  have h₂ : ∀ i, onAxis V i (asReal y i) := fun i => ⟨_,hv i,rfl⟩
  apply weaken (together (onAxis V) h₁ h₂ fun i => axis_choice (hu i) (hv i) hn (hd i))
  intro z hz
  choose t ht he using hz
  exact ⟨_,(V.mem_support t).mpr ht,funext he⟩

end DN.Stretch
end FourTerm
