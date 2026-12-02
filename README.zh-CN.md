# physics — 流动空间大一统理论 Lean 证明仓库

[English](README.md) · [MIT 许可证](LICENSE)

这是从 `ProjectionPhysics` 项目压缩出的干净 Lean 仓库：只保留 README 九步推导链所需的主线、中微子/隐纤维支线、强耦合晶格证明，以及不可删除的编译依赖。
> 理论口径以本项目 README 为准：空间场 `C` 是唯一动力学场，`|C| = c`；质量是内部运动对空间流的锚定；时间是偏离空间流；电磁是 `C` 的运动学；引力是 `C` 的非均匀性；离散谱、规范结构与反引力控制逐层导出。

---

## 1. 仓库范围

当前共 81 个 Lean 文件：

| 部分 | 文件数 | 说明 |
|---|---:|---|
| `ProjectionPhysics/*.lean` | 21 | 主线：光速、度规、质量锚定、电磁、引力/反引力、μ 控制、等离子体等 |
| `ProjectionPhysics/Explorations/` | 36 | 中微子/隐纤维、质量权重桥、统计/闭包与最小编译依赖 |
| `ProjectionPhysics/Archive/` | 12 | 主线实际 import 所需的最小兼容依赖；不是当前理论主线 |
| `SpiralLattice/` + 顶层晶格入口 | 10 | 无 Mathlib 依赖的强耦合晶格证明与审计入口 |
| 顶层聚合/入口 | 2 | `ProjectionPhysics.lean`、`Main.lean` |

删除类别：早期 HIBS/隐数代数与事件时钟、胶球/色/YM、以太/频带/振动坐标探索、双缝/黑洞/纠缠、twistor、QFT-flow、质量账本等。保留的 `GlueballBridge`/`SU3Bridge` 仅因主线兼容依赖而存在，不作为当前推导链内容。

---

## 2. 大一统理论推导链

### Step 0 — 公设锚点

| ID | 内容 | Lean 锚点 |
|---|---|---|
| SLS1 | `|C| = c`，空间场速度普适 | `SpaceLightSpeed.lean` |
| SLS2/SM3 | 随空间共动 `dτ = 0` | `SpaceMetric.lean` |
| MC1 | `m² = |ψ|²`，质量 = 锚定 | `MinimalCoreMathlib.lean` |
| MS1–MS5 | `E=-∂tC`，`B=∇×C` | `MaxwellSpace.lean`、`SpaceField3D.lean` |
| GQF1–GQF2 | `P=m(C-v)` | 主线四力分解 |
| SG11 | `Φ=½v²` 弱场匹配 | `SpaceGravity.lean` |
| GCA2 | `Q_A=0 ⇔ ∇Φ=0` | `GravityControl.lean` |
| AMC1/TD7 | `m_eff=s(1-μ)`，`μ_{n+1}=μ_n+η(1-μ_n)` | `MassCancellation.lean`、`MuFieldCoupling.lean` |

### Step 1 — 时间

\[
d\tau^2=dt^2-\frac{dx^2}{c^2}
\]

共动/光子：\(dx=c\,dt\Rightarrow d\tau^2=0\)；有质量物质：\(|dx|<c\,dt\Rightarrow d\tau^2>0\)。时间是偏离空间流的读数。

### Step 2 — 质量与质量取消

\[
m^2=|\psi|^2,\qquad \psi\ne0\Rightarrow m>0
\]

\[
m_{\rm eff}=s(1-\mu),\qquad \mu=1\Rightarrow m_{\rm eff}=0
\]

这是共动/自由落体条件；悬浮还需要 Step 5 的 \(Q_A\approx0\)。

### Step 3 — 电磁

\[
E=-\partial_t C,\qquad B=\nabla\times C
\]

\[
\partial_t B=-\nabla\times E
\]

\[
\partial_t E=c^2\nabla\times B
\iff
\partial_t^2 C=c^2\nabla^2 C
\]

电荷量子化与 \(e\) 的数值仍是输入。

### Step 4 — 四力

\[
P=m(C-v)
\]

\[
\frac{dP}{dt}=(dm)C+m(dC)-(dm)v-m(dv)
\]

四通道分别为电、核、磁、引力/惯性；这是代数恒等式，物理命名是解释层。

### Step 5 — 引力与反引力

\[
g_{tt}=1-\frac{v^2}{c^2},\qquad g_{tt}=1-\frac{2\Phi}{c^2}
\]

\[
\boxed{\Phi=\tfrac12 v^2},\qquad a=-\nabla\Phi
\]

\[
Q_A(v)=\sum_{i\in A}(v_i-\bar v_A)^2
\]

\[
Q_A=0\iff\nabla\Phi=0\iff\text{A 区域引力关闭}
\]

### Step 6 — 可控 μ

\[
\eta=1-\frac{Q_A(v)}{Q_A(v_0)},\qquad
\mu_{n+1}=\mu_n+\eta(1-\mu_n)
\]

\[
\mu_n=1-(1-\eta)^n(1-\mu_0)
\]

\[
\eta_{\rm ctrl}=
\begin{cases}
0,&\mu\ge\mu_T\\
\min(\eta_{\rm inj},(\mu_T-\mu)/(1-\mu)),&\mu<\mu_T
\end{cases}
\]

基础元器件场源判据：

\[
\Gamma_1+\Gamma_2=0,\ R_1=R_2
\Rightarrow Q_A(C_1+C_2)\to0
\Rightarrow \eta\to1
\]

### Step 7 — 离散谱与规范结构

\[
e^{i\Delta}=1\Rightarrow\Delta\in2\pi\mathbb Z
\]

\[
P^2=P
\]

2π/4π 闭包给出玻色/费米二分；链路变量与绕数给出整数 `N`。晶格侧由 `SpiralLattice` 给出 Gauss、string theorem 与 gap theorem。

### Step 8 — 正确读取“快”和“瞬时”

\[
v_{\rm ph}=\omega/k,\qquad v_g=d\omega/dk
\]

\(k\to0\) 给相速度无界但 \(\omega\to0\)，不是信道；拖曳型 \(c+v\) 与层级型 \(c_2=\text{ratio}\cdot c\) 是不同对象，`ratio=1` 无新速度。

### Step 9 — 中微子与隐纤维前沿

\[
\mathcal S=(C,\theta,\mu),\qquad q=D_xC
\]

\[
m=2n+1\Rightarrow\theta=\frac{n+1/2}{R}
\]

已证：结构骨架、反向对合、闭包符号、零散度、质量权重桥。未证：三味计数、PMNS 数值、CP 相位、精确质量、截面和弱手征。

---

## 3. 构建与检查

```bash
lake build
lake build ProjectionPhysics SpiralLattice
lake env lean Audit.lean
```

`ProjectionPhysics.lean` 是主线聚合入口，`SpiralLattice.lean` 是晶格证明入口，`Audit.lean` 打印晶格主定理所依赖的公理。

---

## 4. 诚实边界

- 本仓库只包含框架内形式化证明，不声称完成实验验证或连续极限证明。
- 质量标度、耦合常数、PMNS 数值、弱截面、实验 \(R_{ci}\) 标定仍不在已证范围内。
- “已证”指在上述公设与模型选择内已证，不等于标准 Clay Yang–Mills 问题被解决。
- Lean 编译通过不等于物理理论被实验确认。
