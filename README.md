# physics — Lean Proofs for Flowing-Space Unification

[中文版](README.zh-CN.md) · [MIT License](LICENSE)

A cleaned Lean repository derived from the `ProjectionPhysics` project. It keeps only the main line, neutrino/hidden-fiber branch, strong-coupling lattice proofs, and unavoidable compile dependencies needed by the nine-step derivation chain in this README.

> Theory anchor: the space field `C` is the single dynamical field with `|C| = c`; mass is anchoring of internal motion to space flow; time is deviation from that flow; electromagnetism is kinematics of `C`; gravity is non-uniformity of `C`; discrete spectra, gauge structure and anti-gravity control are derived layer by layer.

---

## 1. Scope

The repository currently contains 100 Lean files:

| Part | Files | Description |
|---|---:|---|
| `ProjectionPhysics/*.lean` | 21 | Main line: light speed, metric, mass anchoring, electromagnetism, gravity/anti-gravity, μ control, plasma |
| `ProjectionPhysics/Explorations/` | 55 | Neutrino/hidden fiber, flavour/PMNS/CP frontier, mass-weight bridges, statistics/closure, and minimal compile dependencies |
| `ProjectionPhysics/Archive/` | 12 | Minimal compatibility dependencies required by actual imports; not current theory |
| `SpiralLattice/` and top-level lattice entries | 10 | Mathlib-free strong-coupling lattice proofs and audit entry |
| Top-level aggregate/entry | 2 | `ProjectionPhysics.lean`, `Main.lean` |

Removed categories: early HIBS/hidden algebra and event clocks, glueball/colour/YM, aether/band/vibration-frame, double-slit/black-hole/entanglement, twistor, QFT-flow, mass bookkeeping, and similar branches. The retained `GlueballBridge`/`SU3Bridge` exist only as compile dependencies, not as current derivation content.

---

## 2. Unified-theory derivation chain

### Step 0 — Postulate anchors

| ID | Content | Lean anchor |
|---|---|---|
| SLS1 | `|C| = c`, universal space-field speed | `SpaceLightSpeed.lean` |
| SLS2/SM3 | Comoving ⇒ `dτ = 0` | `SpaceMetric.lean` |
| MC1 | `m² = |ψ|²`, mass = anchoring | `MinimalCoreMathlib.lean` |
| MS1–MS5 | `E=-∂tC`, `B=∇×C` | `MaxwellSpace.lean`, `SpaceField3D.lean` |
| GQF1–GQF2 | `P=m(C-v)` | main-line four-force split |
| SG11 | `Φ=½v²` weak-field matching | `SpaceGravity.lean` |
| GCA2 | `Q_A=0 ⇔ ∇Φ=0` | `GravityControl.lean` |
| AMC1/TD7 | `m_eff=s(1-μ)`, `μ_{n+1}=μ_n+η(1-μ_n)` | `MassCancellation.lean`, `MuFieldCoupling.lean` |

### Step 1 — Time

$$
d\tau^2=dt^2-\frac{dx^2}{c^2}
$$

Comoving/photon: $dx=c\,dt\Rightarrow d\tau^2=0$; massive matter: $|dx|<c\,dt\Rightarrow d\tau^2>0$. Time is the reading of deviation from space flow.

### Step 2 — Mass and mass cancellation

$$
m^2=|\psi|^2,\qquad \psi\ne0\Rightarrow m>0
$$

$$
m_{\rm eff}=s(1-\mu),\qquad \mu=1\Rightarrow m_{\rm eff}=0
$$

This is the comoving/free-fall condition; levitation additionally requires $Q_A\approx0$ from Step 5.

### Step 3 — Electromagnetism

$$
E=-\partial_t C,\qquad B=\nabla\times C
$$

$$
\partial_t B=-\nabla\times E
$$

$$
\partial_t E=c^2\nabla\times B
\iff
\partial_t^2 C=c^2\nabla^2 C
$$

Charge quantisation and the numerical value of $e$ remain inputs.

### Step 4 — Four forces

$$
P=m(C-v)
$$

$$
\frac{dP}{dt}=(dm)C+m(dC)-(dm)v-m(dv)
$$

The four channels are electric, nuclear, magnetic, and gravitational/inertial; this is an algebraic identity, while the physical names are interpretation.

### Step 5 — Gravity and anti-gravity

$$
g_{tt}=1-\frac{v^2}{c^2},\qquad g_{tt}=1-\frac{2\Phi}{c^2}
$$

$$
\boxed{\Phi=\tfrac12 v^2},\qquad a=-\nabla\Phi
$$

$$
Q_A(v)=\sum_{i\in A}(v_i-\bar v_A)^2
$$

$$
Q_A=0\iff\nabla\Phi=0
$$

Equivalently, gravity is off in region A.

### Step 6 — Controllable μ

$$
\eta=1-\frac{Q_A(v)}{Q_A(v_0)},\qquad
\mu_{n+1}=\mu_n+\eta(1-\mu_n)
$$

$$
\mu_n=1-(1-\eta)^n(1-\mu_0)
$$

$$
\eta_{\rm ctrl}=
\begin{cases}
0,&\mu\ge\mu_T\\
\min(\eta_{\rm inj},(\mu_T-\mu)/(1-\mu)),&\mu<\mu_T
\end{cases}
$$

Basic-component field-source criterion:

$$
\Gamma_1+\Gamma_2=0,\ R_1=R_2
\Rightarrow Q_A(C_1+C_2)\to0
\Rightarrow \eta\to1
$$

### Step 7 — Discrete spectra and gauge structure

$$
e^{i\Delta}=1\Rightarrow\Delta\in2\pi\mathbb Z
$$

$$
P^2=P
$$

2π/4π closure gives the boson/fermion dichotomy; link variables and windings give integer `N`. On the lattice side, `SpiralLattice` provides Gauss, string theorem, and gap theorem.

### Step 8 — Reading “fast” and “instantaneous” correctly

$$
v_{\rm ph}=\omega/k,\qquad v_g=d\omega/dk
$$

$k\to0$ gives unbounded phase speed but $\omega\to0$, hence no channel; drag-type $c+v$ and hierarchy-type $c_2=\mathrm{ratio}\cdot c$ are distinct, and `ratio=1` means no new speed.

### Step 9 — Neutrino and hidden-fiber frontier

$$
\mathcal S=(C,\theta,\mu),\qquad q=D_xC
$$

$$
m=2n+1\Rightarrow\theta=\frac{n+1/2}{R}
$$

Proved: structural skeleton, reversal involution, closure sign, zero divergence, mass-weight bridges. Not proved: three-flavour count, PMNS numbers, CP phase, exact masses, cross sections, or weak chirality.

---

## 3. Build and checks

```bash
lake build
lake build ProjectionPhysics SpiralLattice
lake env lean Audit.lean
```

`ProjectionPhysics.lean` is the main aggregate entry, `SpiralLattice.lean` the lattice entry, and `Audit.lean` prints the axioms used by the main lattice theorems.

---

## 4. Honest boundaries

- The repository contains framework-internal formal proofs only; it does not claim experimental validation or a continuum-limit proof.
- Mass scales, coupling constants, PMNS numbers, weak cross sections, and experimental $R_{ci}$ calibration remain outside the proved scope.
- “Proved” means proved under the stated postulates and model choices, not that the standard Clay Yang–Mills problem is solved.
- A successful Lean build is not experimental confirmation of the physical theory.

---

## License

MIT. See [LICENSE](LICENSE).
